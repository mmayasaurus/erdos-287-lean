#!/usr/bin/env bash
# Run from the certificate folder, with Lean 4.37.1 on PATH.
# The generated SloanSuffix modules import Compute; compile it first.
set -euo pipefail
cd "$(dirname "$0")"
printf '%s  %s\n' 477f31ea9437ad1986b675573afc239199874e72603dd14a594195a5347af099 sloan-certificate.txt | sha256sum -c -
mkdir -p replay
if [ -f Compute.lean ]; then cp -p Compute.lean replay/Compute.lean; fi
python3 generate_suffix.py
cd replay
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
test -f Compute.olean || lean -j 1 -o Compute.olean Compute.lean
jobs=${JOBS:-2}
pids=()
for lane in $(seq 0 $((jobs-1))); do
 (for i in $(seq $((12*lane)) $((12*jobs)) 5076); do
  n=$(printf 'SloanSuffix%04d' "$i")
  if [ ! -f "$n.olean" ] || [ "$n.lean" -nt "$n.olean" ] || [ Compute.olean -nt "$n.olean" ]; then
   echo "$(date -u +%FT%TZ) $n starting"
   lean -j 1 --tstack=131072 -o "$n.olean" "$n.lean" >"$n.log" 2>&1 || { cat "$n.log"; exit 1; }
   echo "$(date -u +%FT%TZ) $n passed"
  fi
 done) >"sloan-lane-$lane.log" 2>&1 &
 pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do wait "$pid" || failed=1; done
test "$failed" -eq 0
for n in SloanJoin*.lean; do
 case "$n" in SloanJoin[0-9][0-9][0-9][0-9].lean)
  lean -j 1 --tstack=131072 -o "${n%.lean}.olean" "$n" >"${n%.lean}.log" 2>&1
  ;;
 esac
done
