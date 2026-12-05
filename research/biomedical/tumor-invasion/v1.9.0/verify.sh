#!/bin/sh
set -eu
packet=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?formal-conjectures directory}" && pwd)
oma=$(cd "${2:?open-math-agents directory}" && pwd)
build=$(mktemp -d)
trap 'rm -r "$build"' EXIT
mkdir -p "$build/OMAStatements" "$build/proofs" "$build/statements"
test "$(git hash-object "$packet/vendor/WaveConstruction.lean")" = 54bf440d03f35198eab8fb4afc04b5a93f245c02
test "$(git hash-object "$packet/OMAStatements/S_arxiv_2107_11106.lean")" = 953ce778b7a3d326b20da68b3d2afabc81a53a16
cp "$packet/vendor/WaveConstruction.lean" "$build/proofs/arxiv-2107.11106.lean"
cp "$packet/OMAStatements/S_arxiv_2107_11106.lean" "$build/statements/arxiv-2107.11106.lean"
cd "$build"
python3 -I "$oma/tools/lint.py" proofs/arxiv-2107.11106.lean "$oma/data/catalog.json" > lint.json
python3 -c 'import json; assert json.load(open("lint.json"))["ok"]; print("Pinned upstream wave construction passed official submission lint.")'
python3 - "$packet" <<'PY'
from pathlib import Path
import re, sys
for p in Path(sys.argv[1]).glob("*.lean"):
    if p.name != "Audit.lean":
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b|^\s*#',p.read_text(),re.M), p
print("All six new Lean modules passed the source scan.")
PY
cd "$project"
lake env sh -eu -c '
  export LEAN_PATH="$2:$LEAN_PATH"
  lean -R "$1" -o "$2/OMAStatements/S_arxiv_2107_11106.olean" "$1/OMAStatements/S_arxiv_2107_11106.lean" > "$2/statement.log"
  lean -R "$1/vendor" -o "$2/WaveConstruction.olean" "$1/vendor/WaveConstruction.lean" > "$2/vendor.log"
  for name in Flux Ramp Capacity DenseBounds DenseLimit SaturatedEdge; do
    lean -DwarningAsError=true -R "$1" -o "$2/$name.olean" "$1/$name.lean"
  done
  lean -DwarningAsError=true "$1/Audit.lean" > "$2/audit.log"
' _ "$packet" "$build"
python3 - "$packet/Audit.lean" "$build/audit.log" <<'PY'
from pathlib import Path
import sys
wanted=[s.split()[-1] for s in Path(sys.argv[1]).read_text().splitlines() if s.startswith("#print axioms ")]
actual=Path(sys.argv[2]).read_text().splitlines()
assert len(wanted)==12 and actual==[f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in wanted], actual
print(*actual, sep="\n")
PY
python3 "$packet/check_bounds.py"
