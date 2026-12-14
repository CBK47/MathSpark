#!/bin/sh
# Regenerate the generic proof files: scripts/gen_all.sh [LEAFMAX] [NFILES]
set -e
cd "$(dirname "$0")/.."
LEAF=${1:-6000}; NF=${2:-10}
python3 scripts/gen_witnesses.py > MathSparkLean/Gen/Witnesses.lean
cc -O2 -o .lake/gencert scripts/gencert.c
for spec in ${ONLY:-g7_n31:7 g8_n36:8 g9_n42:9 g10_n44:10}; do
  name=${spec%%:*}; k=${spec##*:}
  [ -f witnesses/$name.g6 ] || continue
  n=$(python3 -c "import sys; print(ord(open('witnesses/$name.g6').read()[0]) - 63)")
  dir=MathSparkLean/Gen/W/$name; rm -rf "$dir"; mkdir -p "$dir"
  printf 'import MathSparkLean.Gen.Soundness\nimport MathSparkLean.Gen.Witnesses\n\nnamespace MathSpark.Gen.W.%s\nopen MathSpark.Gen\n\ntheorem rows : RowsOK %s Witness.%s := by unfold RowsOK; decide +kernel\n\nend MathSpark.Gen.W.%s\n' \
    "$name" "$n" "$name" "$name" > "$dir/Rows.lean"
  .lake/gencert "$name" "$k" "$(cat witnesses/$name.g6)" "$LEAF" "$NF" "$dir"
done
