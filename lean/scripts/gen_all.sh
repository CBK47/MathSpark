#!/bin/sh
# Regenerate the generic proof files: scripts/gen_all.sh [LEAFMAX] [NFILES]
set -e
cd "$(dirname "$0")/.."
LEAF=${1:-6000}
mkdir -p .lake
stage=$(mktemp -d .lake/gencert.XXXXXXXX)
trap 'rm -rf "$stage"' EXIT
python3 scripts/gen_witnesses.py > "$stage/Witnesses.lean"
cc -O2 -o "$stage/gencert" scripts/gencert.c
for spec in ${ONLY:-g7_n31:7 g8_n36:8 g9_n42:9 g10_n44:10}; do
  name=${spec%%:*}; k=${spec##*:}
  case "$name" in ''|[0-9]*|*[!a-zA-Z0-9_]*) echo "Invalid witness name: $name" >&2; exit 1;; esac
  case "$name" in
    g7_n31) files=4;;
    g8_n36) files=8;;
    *) files=20;;
  esac
  nf=${2:-$files}
  graph=$(cat "witnesses/$name.g6")
  n=$(python3 -c 'import networkx as nx, sys; print(len(nx.from_graph6_bytes(sys.argv[1].encode())))' "$graph")
  dir="$stage/$name"
  mkdir "$dir"
  printf 'import MathSparkLean.Gen.Soundness\nimport MathSparkLean.Gen.Witnesses\n\nnamespace MathSpark.Gen.W.%s\nopen MathSpark.Gen\n\ntheorem rows : RowsOK %s Witness.%s := by unfold RowsOK; decide +kernel\n\nend MathSpark.Gen.W.%s\n' \
    "$name" "$n" "$name" "$name" > "$dir/Rows.lean"
  "$stage/gencert" "$name" "$k" "$graph" "$LEAF" "$nf" "$dir"
done
mv "$stage/Witnesses.lean" MathSparkLean/Gen/Witnesses.lean
for dir in "$stage"/*/; do
  target="MathSparkLean/Gen/W/$(basename "$dir")"
  mkdir -p "$target"
  for file in "$target"/L[0-9]*.lean; do
    if [ -f "$file" ] && [ ! -f "$dir$(basename "$file")" ]; then rm "$file"; fi
  done
  mv "$dir"*.lean "$target/"
done
