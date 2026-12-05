#!/bin/sh
set -eu
packet=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd)
repo=$(cd "$2" && pwd)
scratch=$(mktemp -d)
trap 'rm -r "$scratch"' EXIT
cd "$packet"
test "$(git hash-object statements/arxiv-2208.02726.lean)" = 3b33568530046e5a4bd3dbcba7915fcb6ad594ef
test "$(git hash-object proofs/arxiv-2208.02726.lean)" = a742cd4faabc5f559e375028bdb1a10f4b573451
python3 -I "$repo/tools/lint.py" proofs/arxiv-2208.02726.lean "$repo/data/catalog.json" > "$scratch/lint"
python3 -c 'import json,sys; assert json.load(open(sys.argv[1]))["ok"]' "$scratch/lint"
mkdir "$scratch/OMAStatements"
cp statements/arxiv-2208.02726.lean "$scratch/OMAStatements/S_arxiv_2208_02726.lean"
cp proofs/arxiv-2208.02726.lean "$scratch/Original.lean"
echo '#print axioms OMA.solution' >> "$scratch/Original.lean"
cd "$project"
lake env sh -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  lean -R "$1" -o "$1/OMAStatements/S_arxiv_2208_02726.olean" "$1/OMAStatements/S_arxiv_2208_02726.lean" > "$1/statement.log"
  lean -DwarningAsError=true "$1/Original.lean" > "$1/pr.log"
  lean -DwarningAsError=true "$2/Raf1.lean" > "$1/new.log"
' _ "$scratch" "$packet"
python3 - "$scratch" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
rows = (p/"pr.log").read_text().splitlines() + (p/"new.log").read_text().splitlines()
names = ["OMA.solution", "Raf1.unique_minset", "Raf1.observed_labels"]
assert rows == [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names], rows
print(*rows, sep="\n")
PY
python3 "$packet/check_designs.py"
