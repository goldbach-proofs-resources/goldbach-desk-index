#!/bin/bash
# Compile one Scratch module with the heavy lock, a memory watchdog and RSS/time logging.
# Usage: bash stage3/build_file.sh Scratch/walk_smalltier_bankA.lean stage3/bankA.build.log
set -u
WS=/home/yanshiqwq/.dsh/storages/session-workspaces/20261130-101938-59fd
export GOLDBACH_REAL_LAKE=/usr/local/lean4-v4.36.0/bin/lake
SRC=$1
LOG=$2
MAXMIN=${3:-150}
case "$LOG" in /*) ;; *) LOG="$WS/proofs/atom-hunt/walk/$LOG" ;; esac
MEM=${LOG}.mem
cd "$WS/goldbach-proofs/lean" || exit 9
: > "$MEM"
AVAIL0=$(free -m | awk '/^内存/{print $7}')
{
  echo "START $(date -Is) src=$SRC available=${AVAIL0}MB"
} > "$LOG"
# peak-RSS sampler
( while true; do r=$(ps -eo rss,comm | awk '$2=="lean"{print $1}'); sw=$(free -m | awk '/^交换/{print $3}'); echo "$(date +%s) ${r:-0} ${sw:-0}" >> "$MEM"; sleep 5; done ) &
MON=$!
# memory watchdog (lead 2026-12-04): kill only if available < 150 MB OR swap used > 20000 MB.
# "available < 800 with swap room" is NOT a kill reason: the box has 22 GB swap.
( while sleep 5; do a=$(free -m | awk '/^内存/{print $7}'); sw=$(free -m | awk '/^交换/{print $3}'); if [ "${a:-9999}" -lt 150 ] || [ "${sw:-0}" -gt 20000 ]; then pkill -x lean; echo "WATCHDOG_KILL avail=$a swap_used=$sw" >> "$LOG"; break; fi; done ) &
WD=$!
T0=$(date +%s)
timeout $((MAXMIN*60)) flock -w 7200 "$WS/.locks/heavy.lock" "$GOLDBACH_REAL_LAKE" env lean --tstack=400000 \
  -o "${SRC%.lean}.olean" -i "${SRC%.lean}.ilean" "$SRC" >> "$LOG" 2>&1
RC=$?
T1=$(date +%s)
kill $MON $WD 2>/dev/null
PEAK=$(awk '{if($2>m)m=$2}END{print m+0}' "$MEM")
SWPK=$(awk '{if($3>m)m=$3}END{print m+0}' "$MEM")
{
  echo "EXIT=$RC ELAPSED=$((T1-T0))s PEAK_RSS_KB=$PEAK PEAK_SWAP_MB=$SWPK available_now=$(free -m | awk '/^内存/{print $7}')MB swap_now=$(free -m | awk '/^交换/{print $3}')MB"
} >> "$LOG"
tail -5 "$LOG"
exit $RC
