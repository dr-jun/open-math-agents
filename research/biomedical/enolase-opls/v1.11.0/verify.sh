#!/bin/sh
set -eu
packet=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd)
gmx=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
cd "$project"
audit=$(lake env lean -DwarningAsError=true "$packet/LineMinimum.lean")
test "$audit" = "'EnolaseLine.interior_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]"
echo "$audit"
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 "$packet/line_wells.py" "$gmx"
