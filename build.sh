#!/usr/bin/env bash
# Build targets on the compute host with a 280 s limit and a 14 GB memory cap; print errors, time and peak memory.
cd "$(dirname "$0")" && mkdir -p logs && export PATH=$HOME/.elan/bin:$PATH
timeout 280 systemd-run --user --scope -q -p MemoryMax=14G -p MemorySwapMax=0 /usr/bin/time -v lake build "$@" > logs/last.log 2>&1
echo "EXIT $?" >> logs/last.log
grep -E 'error|declaration uses|Elapsed|Maximum resident|EXIT' -A8 logs/last.log | head -120
