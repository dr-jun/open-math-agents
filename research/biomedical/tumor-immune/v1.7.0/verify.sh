#!/bin/sh
set -eu
packet=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?supply the pinned formal-conjectures checkout}" && pwd)
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 "$packet/check_field.py"
cd "$project"
lake env sh -eu -c '
  export LEAN_PATH="$2:$LEAN_PATH"
  for module in ReturnEnergy AreaRatio; do
    lean -DwarningAsError=true -R "$1" -o "$2/$module.olean" "$1/$module.lean"
  done
  lean -DwarningAsError=true "$1/Audit.lean"
' _ "$packet" "$tmp" >"$tmp/axioms.log"
python3 - "$tmp/axioms.log" <<'PY'
import sys
from pathlib import Path
names = ["primitive_rate", "cycle_integral", "relative_shift", "normalized_convolution_strictMono"]
expected = [f"'TumourReturn.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names]
actual = Path(sys.argv[1]).read_text().splitlines()
assert actual == expected, actual
print(*actual, sep="\n")
PY
python3 "$packet/check_orbits.py"
