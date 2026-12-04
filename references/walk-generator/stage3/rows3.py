#!/usr/bin/env python3
"""M3 step 1: the row states of the small tier, from the precomputed bins (no Lean, no bank).

`WS/.cache/r7/bins/full_0.bin` holds `bins(a_k, j)` for j < 32768 as 32768 u8 per slot, slot 0
= `a_0 = A0`.  For each slot: t1 = sum, t2 = sum j*bins, then `W11bMicro.addBounds` (gen.py) gives
the end state (u, v); the walk states (l, h) per slot are the accumulated values.  This validates
the bins (t1/t2 against an independent sieve on a few slots) and quantifies the key window the
plans must cover.

Writes stage3/rows_smalltier.json.
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
import gen  # noqa: E402

SP = 3145728
A0 = 1000002830352
NREC = 50                     # ceil(3179 / 64)
SLOTS = 3179                  # B = A0 + 3179*SP
# the shards store the slots INTERLEAVED: file s, block k = slot s + 8k (verified against a
# fresh sieve).  Shard 7 is missing, so slots i%8==7 are sieved here on demand.
BINDIR = os.path.join(HERE, '..', '..', '..', '.cache', 'r7', 'bins')
SHARDS = {}
for _s in range(7):
    _p = os.path.join(BINDIR, 'full_%d.bin' % _s)
    if os.path.exists(_p):
        SHARDS[_s] = np.fromfile(_p, dtype=np.uint8)
J = np.arange(32768, dtype=np.uint64)


def slot_bins(i):
    sh, k = i % 8, i // 8
    if sh in SHARDS:
        raw = SHARDS[sh][k * 32768:(k + 1) * 32768]
        if len(raw) == 32768:
            return raw
    return np.array(gen.rough_bins(A0 + i * SP), dtype=np.uint8)


def slot_totals(i):
    raw = slot_bins(i)
    return int(raw.sum()), int((raw.astype(np.uint64) * J).sum())


def main():
    print('shards loaded: %s' % {s: len(b) // 32768 for s, b in SHARDS.items()})
    for i in (0, 1, 7, 8, 64, 3178):
        t1, t2 = slot_totals(i)
        a = A0 + i * SP
        m = gen.rough_bins(a)
        ok = (sum(m) == t1) and (sum(j * b for j, b in enumerate(m)) == t2)
        print('  slot %4d  t1=%d t2=%d  sieve-cross-check %s' % (i, t1, t2, 'OK' if ok else 'FAIL'))
        assert ok, i
    recs = []
    l = h = None
    for i in range(SLOTS):
        a = A0 + i * SP
        t1, t2 = slot_totals(i)
        if l is None:
            l, h = 2 * a * 2 ** 24, 2 * a * 2 ** 24          # start state of the walk (0 is not used)
        l, h = gen.add_bounds(a, l, h, t1, t2)
        if i % 64 == 63 or i == SLOTS - 1:
            recs.append(dict(idx=len(recs), a=a + SP - 64 * SP, end=a + SP, l=l, h=h))
    keys = [(x >> 22) for r in recs for x in (r['l'], r['h'])]
    print('slots %d  records %d' % (SLOTS, len(recs)))
    print('key range of the row states: %d .. %d  (span %d)'
          % (min(keys), max(keys), max(keys) - min(keys)))
    out = dict(A0=A0, B=A0 + SLOTS * SP, slots=SLOTS, records=recs,
               key_min=min(keys), key_max=max(keys))
    json.dump(out, open(os.path.join(HERE, 'rows_smalltier.json'), 'w'))
    print('wrote rows_smalltier.json')


if __name__ == '__main__':
    main()
