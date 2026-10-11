"""Finish evidence after the trust suite; check supplied MS-32 top graphs without claims."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time
from regcheck_gpu import check, checksum, graph6, save
from validate import cpu_hist

out = Path('results/erdos82/MS-42')
core = Path('research/erdos82/MS-42/regcheck-gpu-core')
if not (out / 'trust.json').exists():
    raise SystemExit('Trust suite is incomplete; do not check new candidates.')
trust = json.loads((out / 'trust.json').read_text())
assert trust['status'] == 'PASS' and trust['checksum'] == checksum(trust)
records = [json.loads(line) for line in (out / 'validation.jsonl').read_text().splitlines()]
records = list({record['name']: record for record in records}.values())
assert len(records) == 79 and all(record['histogram_match_both'] for record in records)
save(out / 'validation-summary.json', {'status': 'PASS', 'cases': records,
     'count': len(records), 'completed': time.time(), 'cpu_core_cap': 4})
bench = json.loads((out / 'benchmark.json').read_text())
for row in bench['runs']:
    if 'gpu_kernel_seconds' in row:
        row['gpu_chunk_seconds'] = row.pop('gpu_kernel_seconds')
    matches = [r for r in records if r['m'] == row['m'] and r['k'] == row['threshold']
               and r['input_sha256'] == row['input_sha256']]
    if matches:
        ref = matches[0]
        text = (out / f'{ref["name"]}-cpu.txt').read_text()
        hist, seconds = cpu_hist(text, row['m'], row['threshold'])
        assert hist == json.loads((out / f'benchmark-{row["m"]}-gpu.json').read_text())['hist']
        threads = int(re.search(r'method=both threads=(\d+)', text)[1])
        row.update(cpu_seconds=seconds, cpu_threads=threads, cpu_reference=ref['cpu_reference'],
                   cpu_vs_gpu_wall_ratio=seconds/row['gpu_wall_seconds'])
save(out / 'benchmark.json', bench)
files = list(Path('research/erdos82/MS-42').glob('*.py')) + [
    Path('research/erdos82/MS-42/regcheck-gpu.cu'), Path('research/erdos82/MS-42/regcheck-gpu'),
    core, Path('research/erdos82/MS-42/regcheck-cpu'), Path('results/erdos82/regcheck.c')]
files += list((out / 'inputs').glob('*')) + list((out).glob('*-cpu.txt'))
save(out / 'provenance.json', {'sha256': {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
     'build': 'nvcc --threads 1 -O3 -arch=sm_121', 'cpu_build': 'cc -O3 -pthread',
     'gpu_environment': subprocess.check_output(['nvidia-smi'], text=True),
     'cuda_compiler': subprocess.check_output(['/usr/local/cuda/bin/nvcc', '--version'], text=True)})
print(f'FINISH: {len(records)} trust cases passed; directory monitor handles new MS-32 candidates.', flush=True)
