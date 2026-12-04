#!/usr/bin/env python3
"""M4b/cert: exact certificate pre-check of the 5 `pl2` (pair) products.

For each entry (u,v,a,b) of pl2:  x = bank digits [u,v),  y = `slV a (b-a)` (vSlice with the
weight 2 from TM),  p = x*y, and the test is `certOK`: every 16-bit digit of p is < 2^12
(equivalently p & hiMask 12 NM == 0), the digits of x, y are also < 2^12 (trivially true), and the
digit-sum relation (automatic mod 2^16-1).  The script prints max digit, #atoms in the left slice
and the pass/fail, and writes stage3/cert4.json.
"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))

CW = 26563699
TA = 4 * CW
KS = 17 * CW
WN = 12296720
TM = 9 * CW
EX = 12
NM = 65600000

PL2 = [(j * CW, (j + 1) * CW, (16 - j) * CW, (16 - j) * CW + CW + WN) for j in range(4, 9)]

H = np.load(os.path.join(HERE, 'H_1793966429.npy'), mmap_mode='r')


def sl(t, ln):
    return int.from_bytes(np.asarray(H[t:t + ln]).astype('<u2').tobytes(), 'little')


def atoms(t, ln):
    return int(np.asarray(H[t:t + ln]).sum())


def slv(t, ln):
    """vSlice bankSlice TM t len: weight 2 from TM on."""
    t2 = max(TM, t)
    return sl(t, ln) + (sl(t2, t + ln - t2) << (16 * (t2 - t)))


def max_digit(p, n):
    b = p.to_bytes(2 * n, 'little')
    a = np.frombuffer(b, dtype='<u2')
    return int(a.max()) if len(a) else 0


def main():
    out = []
    for i, (u, v, a, b) in enumerate(PL2):
        t0 = time.time()
        x = sl(u, v - u)
        y = slv(a, b - a)
        na = atoms(u, v - u)
        p = x * y
        n = (v - u) + (b - a)
        md = max_digit(p, n)
        rec = dict(entry=i, u=u, v=v, a=a, b=b, left_atoms=na,
                   bits=p.bit_length(), max_digit=md, ok=(md < (1 << EX)),
                   seconds=round(time.time() - t0, 1))
        out.append(rec)
        print(rec, flush=True)
        json.dump(out, open(os.path.join(HERE, 'cert4.json'), 'w'))
    print('all pairs pass:', all(r['ok'] for r in out))


if __name__ == '__main__':
    main()
