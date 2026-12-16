set -eu
b=$1
python3 emit.py "$b"
python3 -S verify.py "$b.xz" >"$b.vlog" 2>&1 &
v=$!
python3 -S replay.py "$b.xz" >"$b.rlog" 2>&1 &
r=$!
wait "$v"
wait "$r"
tail -2 "$b.vlog"
tail -2 "$b.rlog"
