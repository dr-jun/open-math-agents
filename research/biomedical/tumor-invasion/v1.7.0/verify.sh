#!/bin/sh
set -eu
packet=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?path to formal-conjectures}" && pwd)
oma=$(cd "${2:?path to open-math-agents with data/catalog.json}" && pwd)
build=$(mktemp -d)
trap 'rm -r "$build"' EXIT
mkdir -p "$build/OMAStatements" "$build/proofs" "$build/statements"
test "$(git hash-object "$packet/vendor/WaveConstruction.lean")" = 54bf440d03f35198eab8fb4afc04b5a93f245c02
test "$(git hash-object "$packet/OMAStatements/S_arxiv_2107_11106.lean")" = 953ce778b7a3d326b20da68b3d2afabc81a53a16
cp "$packet/vendor/WaveConstruction.lean" "$build/proofs/arxiv-2107.11106.lean"
cp "$packet/OMAStatements/S_arxiv_2107_11106.lean" "$build/statements/arxiv-2107.11106.lean"
cd "$build"
python3 -I "$oma/tools/lint.py" proofs/arxiv-2107.11106.lean "$oma/data/catalog.json" > lint.json
python3 -c 'import json; assert json.load(open("lint.json"))["ok"]; print("Upstream proof file passes the repository lint.")'
cd "$project"
lake env sh -eu -c '
  export LEAN_PATH="$2:$LEAN_PATH"
  lean -R "$1" -o "$2/OMAStatements/S_arxiv_2107_11106.olean" "$1/OMAStatements/S_arxiv_2107_11106.lean" >"$2/statement.log"
  lean -R "$1/vendor" -o "$2/WaveConstruction.olean" "$1/vendor/WaveConstruction.lean" >"$2/vendor.log"
  for name in FastDegradation SpeedLimit SparseLimit PulledSpeed RateScaling; do
    lean -DwarningAsError=true -R "$1" -o "$2/$name.olean" "$1/$name.lean"
  done
  lean -DwarningAsError=true "$1/Audit.lean" >"$2/audit.log"
' _ "$packet" "$build"
python3 - "$build/audit.log" <<'PY'
from pathlib import Path
import sys
names = 'plateau_polynomial pulled_speed strict_excess_counterexample sparse_plateau compare_wave compare_minimum rate_ratio joint_response density_ratio pulled_inherited closed_transition sparse_closed_transition'.split()
expected = [f"'TumourInvasion.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
got = Path(sys.argv[1]).read_text().splitlines()
assert got == expected, got
print(*got, sep='\n')
PY
python3 "$packet/check_plateau.py"
python3 "$packet/check_scaling.py"
