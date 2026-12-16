#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'import sys
if not __debug__ or sys.version_info < (3,10):
    raise SystemExit("Use Python 3.10 or newer with assertions enabled.")'
printf '%s\n' 'Checking the nested-cover inputs and global certificate'
(
  cd nested-covers
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -c SHA256SUMS
  else
    sha256sum -c SHA256SUMS
  fi
  sh run.sh
)
printf '%s\n' 'Checking the 272-rule witness and finite tests'
sh hash-orders/run.sh --python
printf '%s\n' 'PASS. Numerical and finite checks completed. Run the Lean rebuild separately.'
