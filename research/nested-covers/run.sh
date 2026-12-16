#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -S verify.py global.xz
python3 -S replay.py global.xz
python3 -S baseaudit.py 932750000000
python3 -S nlocal.py
python3 -S checks.py
python3 -S stress.py
python3 -S algebra.py
python3 -S star.py
