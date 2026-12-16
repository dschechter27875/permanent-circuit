#!/bin/sh
set -eu
cd "$(dirname "$0")"
root=$(pwd)
if command -v shasum >/dev/null 2>&1; then
  shasum -a 256 -c SHA256SUMS
else
  sha256sum -c SHA256SUMS
fi
python3 proof/audit_anchors.py
python3 proof/check_paths.py
for script in check_bounds check_cover check_orders check_occupancy; do
    python3 "extra/$script.py"
done
if [ "${1:-}" = "--python" ]; then exit 0; fi
if ! command -v lake >/dev/null 2>&1 && [ -f "$HOME/.elan/env" ]; then . "$HOME/.elan/env"; fi
if [ -d "$root/proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib" ]; then
    cd "$root/proof"
elif [ -d "$HOME/Downloads/Permanent_Checks_Compact/Permanent_Adaptive/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib" ]; then
    cd "$HOME/Downloads/Permanent_Checks_Compact/Permanent_Adaptive"
else
    echo 'First prepare the pinned Mathlib cache as described in README.md.'
    exit 1
fi
ABP_KERNEL_REPLAY=1 lake env python3 "$root/proof/replay_abp.py"
for f in ListCover Occupancy; do
    lake env lean -j2 -DwarningAsError=true "$root/extra/$f.lean"
done
echo 'PASS. The two extensions have partial formal checks only.'
