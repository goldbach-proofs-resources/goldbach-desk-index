#!/usr/bin/env python3
"""Bank histogram of 562-rough integers <= pCap4, with the atoms streamed to disk.

Same computation as `bank_hist.py`, but the atom list is never held in RAM: every sieve
segment appends its integers (`uint64`) and tags (`uint32`) to two binary files, so the
peak is the histogram H (4 B per tag) plus one segment of temporary arrays.

Outputs (stage3/):
  H_<pcap>.npy          int32[0..tg(pcap)]        atoms per tag
  atoms_<pcap>_n.bin    uint64, increasing        the 562-rough integers
  atoms_<pcap>_t.bin    uint32, same order        their tags
  atoms_<pcap>.json      {"count": N}

Usage: python3 stage3/bank_hist2.py <pCap4>
"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
import gen  # noqa: E402
from bank_hist import tags_for_atoms  # noqa: E402

PRIMES = gen.PRIMES_562
SEG = 1 << 25


def main(pcap):
    t0 = time.time()
    top = int(gen.tg(pcap)) + 2
    print('pCap4=%d  tg=%d' % (pcap, top), flush=True)
    H = np.zeros(top + 1, dtype=np.int32)
    fn = os.path.join(HERE, 'atoms_%d_n.bin' % pcap)
    ft = os.path.join(HERE, 'atoms_%d_t.bin' % pcap)
    n_atoms = 0
    lof = open(fn, 'wb')
    tof = open(ft, 'wb')
    lo = 1
    nseg = (pcap + SEG - 1) // SEG
    for si in range(nseg):
        hi = min(lo + SEG - 1, pcap)
        m = hi - lo + 1
        ok = np.ones(m, dtype=bool)
        for p in PRIMES:
            first = ((lo + p - 1) // p) * p
            if first > hi:
                continue
            ok[first - lo::p] = False
        if lo == 1:
            ok[0] = False                       # n = 1: rough but tag 0; not an atom
        idx = np.nonzero(ok)[0]
        if len(idx):
            nn = (idx + lo).astype(np.uint64)
            tgv = np.empty(len(nn), dtype=np.int64)
            lbs = nn <= 384
            if lbs.any():
                for jj, n in enumerate(nn[lbs]):
                    tgv[jj] = int(gen.tg(int(n)))
            if (~lbs).any():
                tgv[~lbs] = tags_for_atoms(nn[~lbs])
            np.add.at(H, tgv, 1)
            nn.astype('<u8').tofile(lof)
            tgv.astype('<u4').tofile(tof)
            n_atoms += len(nn)
        if si % 4 == 0 or si == nseg - 1:
            print('  seg %d/%d  n<=%d  atoms=%d nonzero_tags=%d  %.0fs'
                  % (si + 1, nseg, hi, n_atoms, len(np.nonzero(H)[0]), time.time() - t0),
                  flush=True)
        lo = hi + 1
    lof.close()
    tof.close()
    np.save(os.path.join(HERE, 'H_%d.npy' % pcap), H)
    json.dump({'count': n_atoms}, open(os.path.join(HERE, 'atoms_%d.json' % pcap), 'w'))
    print('done %.0fs  atoms=%d  total=%d  max digit=%d'
          % (time.time() - t0, n_atoms, int(H.sum()), int(H.max())), flush=True)


if __name__ == '__main__':
    main(int(float(sys.argv[1])))
