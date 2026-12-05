#!/bin/sh
set -eu
p=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?formal-conjectures checkout}" && pwd)
build=$(mktemp -d)
trap 'rm -r "$build"' EXIT
cd "$project"
lake env sh -eu -c '
  export LEAN_PATH="$2:$LEAN_PATH"
  lean -DwarningAsError=true -R "$1" -o "$2/BesselProfile.olean" "$1/BesselProfile.lean"
  lean -DwarningAsError=true "$1/Audit.lean" > "$2/audit"
' _ "$p" "$build"
python3 - "$build/audit" <<'PY'
from pathlib import Path
import sys
names="pool_shares profile_derivative share_increases equal_pools".split()
rows=Path(sys.argv[1]).read_text().splitlines()
assert rows==[f"'LipidBessel.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names],rows
print(*rows,sep="\n")
PY
python3 "$p/check_pools.py"
