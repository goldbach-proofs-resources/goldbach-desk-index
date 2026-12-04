#!/usr/bin/env python3
"""Run the pl2 certificate check for entries 2..4 (the risky high-atom left cells)."""
import json, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
CW = 26563699; TA = 4*CW; KS = 17*CW; WN = 12296720; TM = 9*CW; EX = 12
PL2 = [(j*CW, (j+1)*CW, (16-j)*CW, (16-j)*CW + CW + WN) for j in range(4, 9)]
H = np.load(os.path.join(HERE, 'H_1793966429.npy'), mmap_mode='r')
def sl(t, ln): return int.from_bytes(np.asarray(H[t:t+ln]).astype('<u2').tobytes(), 'little')
def atoms(t, ln): return int(np.asarray(H[t:t+ln]).sum())
def slv(t, ln):
    t2 = max(TM, t)
    return sl(t, ln) + (sl(t2, t+ln-t2) << (16*(t2-t)))
def max_digit(p, n):
    b = p.to_bytes(2*n, 'little'); a = np.frombuffer(b, dtype='<u2')
    return int(a.max()) if len(a) else 0
out = []
for i in range(2, 5):
    u, v, a, b = PL2[i]; t0 = time.time()
    x = sl(u, v-u); y = slv(a, b-a); na = atoms(u, v-u); p = x*y
    n = (v-u) + (b-a); md = max_digit(p, n)
    rec = dict(entry=i, u=u, v=v, a=a, b=b, left_atoms=na, bits=p.bit_length(),
               max_digit=md, ok=(md < (1 << EX)), seconds=round(time.time()-t0, 1))
    out.append(rec); print(rec, flush=True)
    json.dump(out, open(os.path.join(HERE, 'cert4b.json'), 'w'))
print('entries 2..4 all pass:', all(r['ok'] for r in out))
