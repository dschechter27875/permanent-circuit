#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -S -c 'import sys
if not __debug__ or sys.version_info < (3,10):
    raise SystemExit("Use Python 3.10 or newer with assertions enabled.")'
(cd structured && python3 -S check.py)
(cd width && python3 -S saddle.py && python3 -S other_cases.py)
cd modular
for script in profiles second periodic prices geometry six triples interpolate; do
    python3 -S "$script.py"
done
