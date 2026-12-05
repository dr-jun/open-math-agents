#!/bin/sh
set -eu
p=$(cd "$(dirname "$0")" && pwd)
python3 "$p/check_signed.py"
