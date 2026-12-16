#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
if ! command -v lake >/dev/null 2>&1 && [ -f "$HOME/.elan/env" ]; then
    . "$HOME/.elan/env"
fi
if [ -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/LinearAlgebra/Matrix/Permanent.olean ]; then
    :
elif [ -f "$HOME/Downloads/Permanent_Checks_Compact/Permanent_Adaptive/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/LinearAlgebra/Matrix/Permanent.olean" ]; then
    cd "$HOME/Downloads/Permanent_Checks_Compact/Permanent_Adaptive"
elif [ -f "$here/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/LinearAlgebra/Matrix/Permanent.olean" ]; then
    cd "$here"
else
    echo 'This replay needs the Lean 4.19.0 Mathlib cache. Follow the fresh-install instructions in README_ABP.md.' >&2
    exit 1
fi
printf '%s\n' 'Rebuilding all project modules with the local Mathlib cache.'
lake env python3 "$here/replay_abp.py"
