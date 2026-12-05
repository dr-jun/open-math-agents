#!/bin/sh
set -eu
packet=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?formal-conjectures project path}" && pwd)
scratch=$(mktemp -d)
trap 'rm -r "$scratch"' EXIT
cd "$project"
lake env sh -eu -c '
  export LEAN_PATH="$2:$LEAN_PATH"
  lean -DwarningAsError=true -R "$1" -o "$2/FluxRigidity.olean" "$1/FluxRigidity.lean"
  lean -DwarningAsError=true "$1/Audit.lean" > "$2/audit.log"
' _ "$packet" "$scratch"
python3 - "$scratch/audit.log" <<'PY'
from pathlib import Path
import sys
names = ["loss_eq_zero", "loss_pos", "loss_nonneg", "flux_subtraction",
         "gradients_vanish", "constant_if_high"]
lines = Path(sys.argv[1]).read_text().splitlines()
assert len(lines) == len(names), lines
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, line in zip(names, lines):
    prefix = f"'CrossDiffusion.{name}' depends on axioms: ["
    assert line.startswith(prefix) and line.endswith("]"), line
    assert set(line[len(prefix):-1].split(", ")) <= allowed, line
print(*lines, sep="\n")
PY
