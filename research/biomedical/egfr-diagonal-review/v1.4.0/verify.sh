#!/bin/sh
set -eu
packet=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd)
cd "$project"
lake env lean -DwarningAsError=true "$packet/ResponseTables.lean"
python3 "$packet/check_tables.py"
