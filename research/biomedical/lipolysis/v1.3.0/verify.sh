#!/bin/sh
set -eu
packet=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?path to formal-conjectures}" && pwd)
build=$(mktemp -d)
trap 'rm -r "$build"' EXIT
cd "$project"
lake env sh -eu -c '
  export LEAN_PATH="$2:$LEAN_PATH"
  lean -DwarningAsError=true -R "$1" -o "$2/FastTransfer.olean" "$1/FastTransfer.lean"
  lean -DwarningAsError=true "$1/Audit.lean" > "$2/audit.log"
' _ "$packet" "$build"
python3 - "$build/audit.log" <<'PY'
import sys
from pathlib import Path
lines=[f"'FastTransfer.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in ['coefficients','error_equation','track_error']]
assert lines == Path(sys.argv[1]).read_text().splitlines()
print(*lines,sep=chr(10))
PY
python3 "$packet/check_expansion.py"
