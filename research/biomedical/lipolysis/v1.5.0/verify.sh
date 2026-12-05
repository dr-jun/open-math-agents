#!/bin/sh
set -eu
packet=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd)
repo=$(cd "$2" && pwd)
scratch=$(mktemp -d)
trap 'rm -r "$scratch"' EXIT
cd "$packet"
test "$(git hash-object statements/arxiv-2209.06667.lean)" = 5822d4e998549730c3ec536484990781a7d12198
test "$(git hash-object proofs/arxiv-2209.06667.lean)" = 180b2c35569225c96154aba86ead568fa26aca4f
python3 -I "$repo/tools/lint.py" proofs/arxiv-2209.06667.lean "$repo/data/catalog.json" > "$scratch/lint"
python3 - "$scratch/lint" <<'PY'
import json, sys
assert json.load(open(sys.argv[1]))["ok"]
print("Registered proof matches official blob and passes repository lint.")
PY
mkdir -p "$scratch/OMAStatements"
cp statements/arxiv-2209.06667.lean "$scratch/OMAStatements/S_arxiv_2209_06667.lean"
cp proofs/arxiv-2209.06667.lean "$scratch/PrAudit.lean"
echo '#print axioms OMA.solution' >> "$scratch/PrAudit.lean"
cd "$project"
lake env sh -eu -c '
  export LEAN_PATH="$2:$LEAN_PATH"
  lean -R "$2" -o "$2/OMAStatements/S_arxiv_2209_06667.olean" "$2/OMAStatements/S_arxiv_2209_06667.lean" > "$2/statement.log"
  lean -DwarningAsError=true "$2/PrAudit.lean" > "$2/pr.log"
  for name in Source ClockRate Passage Hitting DepletionTime ModelLimit; do
    lean -DwarningAsError=true -R "$1" -o "$2/$name.olean" "$1/$name.lean"
  done
  lean -DwarningAsError=true "$1/Audit.lean" > "$2/audit.log"
' _ "$packet" "$scratch"
python3 - "$scratch" <<'PY'
import sys
from pathlib import Path
p = Path(sys.argv[1])
names = ["OMA.solution"] + ["LipolysisClock." + n for n in
    "tg_nullcline pool_deriv pool_le_one clock_rates passage_time unique_passage fatty_acid_fraction depletion_clock log_clock_limit source_depletion_limit".split()]
checked = (p/"pr.log").read_text().splitlines() + (p/"audit.log").read_text().splitlines()
assert checked == [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names], checked
print(*checked, sep="\n")
PY
python3 "$packet/check_time.py"
