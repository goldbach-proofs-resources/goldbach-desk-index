#!/usr/bin/env python3
"""Cell emitter for the W11b psi-interval walk atom file (M1 stage).

M1: rebuild the bank layer of ONE accepted cell (Task875e cell 5, 5 parts) from OUR data:
  * the histogram H / atom list of stage3/bank_hist.py (`atoms_<pcap>.npz`, `H_<pcap>.npy`),
  * our own cut arithmetic (leaf units -> parts, `a_i = tg(lo_i + 1) - 1`, ...),
and emit a standalone Lean file that
  * imports `Scratch.walk_probe_defs` (the already compiled definitions + literal values of
    the accepted file; 424 MB olean, built once, so M1 pays no bank-literal compile),
  * DECLARES the cell's literals with our data (`qbp5_i := natK (bankPart ...)`, `qpc5`,
    `qpck5`, `qpcv5`) -- the kernel recomputes them, so a wrong cut/tree fails the compile,
  * PROVES `qbp5_i_pos` (`decide +kernel`), `qpc5_eq` (the p6f_* chain), `qpck5_pos`,
    `qpcv5_eq` (cell_of), exactly the script the emitter must produce for M2,
  * holds the p6f_* lemma statements as verbatim section hypotheses (conditional theorems;
    the accepted proofs of those lemmas are reused in M2, this file only validates the
    generated script against their real types).

Usage:
  python3 stage3/gencell.py check     # data checks only (no Lean)
  python3 stage3/gencell.py emit      # + write Scratch/walk_m1_cell5.lean
  python3 stage3/gencell.py all       # check + emit

The emitted text is also compared, token by token, with the accepted cell-5 block of
Task875e (definitions byte for byte, proofs after `q`-prefix removal).
"""
import os
import re
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
WALK = os.path.dirname(HERE)
WS = os.path.abspath(os.path.join(WALK, '..', '..', '..'))
SCratch_LEAN = os.path.join(WS, 'goldbach-proofs', 'lean', 'Scratch')

sys.path.insert(0, WALK)
sys.path.insert(0, HERE)
import gen  # noqa: E402
from gen import tg, unf_o, part_o, part_c, bank_part, low_mask  # noqa: E402

CELL = 5
PREFIX = 'q'                      # our names: qbp5_0, qpc5, ...
RATIO = gen.RATIO                 # the accepted cut ratio (1.4995)

# ----------------------------------------------------------------------------------------
# data
# ----------------------------------------------------------------------------------------
def load_data(pcap):
    """atoms + histogram of a cap: the streamed form (bank_hist2) or the npz form."""
    nb = os.path.join(HERE, 'atoms_%d_n.bin' % pcap)
    tb = os.path.join(HERE, 'atoms_%d_t.bin' % pcap)
    H = np.load(os.path.join(HERE, 'H_%d.npy' % pcap), mmap_mode='r')
    if os.path.exists(nb) and os.path.exists(tb):
        # in RAM: `np.searchsorted` on a memmap re-reads the whole file (5 s per lookup)
        return (np.fromfile(nb, dtype=np.uint64), np.fromfile(tb, dtype=np.uint32), H)
    a = np.load(os.path.join(HERE, 'atoms_%d.npz' % pcap))
    return a['n'], a['tag'], H


def row_leaf(rho):
    lo, hi = 192 * rho, 192 * (rho + 1)
    return dict(kind='rowLeaf', rho=rho, lo=lo, hi=hi, base=tg(lo + 1) - 1,
                expr='(tree rowLeaf 0 %d)' % rho)


def unit_digits(u, N, T):
    """Digits of the 562-rough atoms of (lo, hi] at 16-bit offsets tag - base.

    Only the offsets that occur are touched (a leaf's tag span can be millions of digits
    even when it holds a handful of atoms); the 16-bit buffer is the part's digit span.
    """
    # NB: a Python-int key makes numpy cast the 1.27 GB uint64 array on every call (2 s);
    # pass a matching numpy scalar instead.
    i0 = np.searchsorted(N, np.uint64(u['lo']), side='right')
    i1 = np.searchsorted(N, np.uint64(u['hi']), side='right')
    off = T[i0:i1].astype(np.int64) - u['base']
    if len(off) == 0:
        return 0
    uni, cnt = np.unique(off, return_counts=True)
    buf = np.zeros(int(off.max()) + 1, dtype='<u2')
    buf[uni] = cnt
    return int.from_bytes(buf.tobytes(), 'little')


def units_for_window(TA, end):
    """The rowLeaf units whose tag-digit range intersects the cell window [TA, end).

    The accepted cells live on the uniform tag grid `cell c = [c*CW, (c+1)*CW)`, which is NOT
    aligned with the leaf-tag boundaries; a unit is kept iff its digits `[base_r + 1, base_{r+1} + 1)`
    intersect the window (the below/above conditions of the first/last part then truncate).
    """
    base = [None] + [tg(192 * r + 1) - 1 for r in range(1, 128)]
    rs = [r for r in range(1, 128)
          if base[r] + 1 < end and (base[r + 1] + 1 if r + 1 < 128 else None) is not None
          and base[r + 1] + 1 > TA]
    assert rs, 'no leaf unit intersects the window'
    assert rs == list(range(rs[0], rs[-1] + 1)), rs
    return [row_leaf(r) for r in rs], rs[0], rs[-1] + 1


# ----------------------------------------------------------------------------------------
# the bank tree's leaf units (the granularity of a cell's J), canonical order
# ----------------------------------------------------------------------------------------
WORD = 3145728


def unit_leafS(i, leaf):
    w = 24 << i
    lo = w * leaf
    hi = lo + w * 64
    return dict(kind='leafS', i=i, leaf=leaf, lo=lo, hi=hi, base=tg(lo + 1) - 1,
                expr='(tree (leafS %d) 6 %d)' % (i, leaf // 64))


def unit_blockL(e, j):
    w = 196608 << e
    lo = w * j
    hi = lo + w
    return dict(kind='blockL', e=e, j=j, lo=lo, hi=hi, base=tg(lo + 1) - 1,
                expr='(blockL %d %d)' % (e, j))


def unit_leafW(w):
    lo = WORD * w
    hi = lo + WORD
    return dict(kind='leafW', w=w, lo=lo, hi=hi, base=tg(lo + 1) - 1,
                expr='(leafW %d)' % w)


def canonical_units(cap):
    """all leaves of the bank tree from integer 384 to the cap, in order.

    rowLeaf 2..127 (integers 384..24576), the seven octaves of `tree (leafS i) 6 q`
    (24576..3145728), blockL e j for e<4 (3145728..50331648), then leafW w (50331648..).
    """
    us = [row_leaf(r) for r in range(2, 128)]
    for i in range(7):
        for q in range(16):
            us.append(unit_leafS(i, 1024 + 64 * q))
    for e in range(4):
        for j in range(16, 32):
            us.append(unit_blockL(e, j))
    W = cap // WORD
    for w in range(16, W + 1):
        u = unit_leafW(w)
        if u['lo'] < cap < u['hi']:
            u['hi'] = cap              # the leaf's histogram is cut at the cap (`wbits`)
        us.append(u)
    assert us[0]['lo'] == 384 and us[-1]['hi'] == cap, (us[0], us[-1], cap)
    for a, b in zip(us, us[1:]):
        assert a['hi'] == b['lo'], ('gap', a, b)
    for u in us:
        assert u['lo'] < cap
    return us


def cells_of(cap, CW, TA):
    """cell windows [c*CW, (c+1)*CW) that cover the tags [TA, tg cap]."""
    assert TA % CW == 0
    c0 = TA // CW
    c1 = tg(cap) // CW
    return list(range(c0, c1 + 1))


def units_of_cell(units, cell_start, cell_end):
    """the units whose tag-digit range intersects [cell_start, cell_end)."""
    idx = [k for k, u in enumerate(units)
           if u['base'] + 1 < cell_end
           and (units[k + 1]['base'] + 1 if k + 1 < len(units) else 1 << 62) > cell_start]
    assert idx, (cell_start, cell_end)
    assert idx == list(range(idx[0], idx[-1] + 1)), ('non-consecutive units', idx)
    return units[idx[0]:idx[-1] + 1]


# ----------------------------------------------------------------------------------------
# our partition of one cell (free choice; the accepted ratio lands on the accepted cuts)
# ----------------------------------------------------------------------------------------
def _max_digit(X, n):
    if X == 0:
        return 0
    a = np.frombuffer(X.to_bytes(2 * n, 'little'), dtype='<u2')
    return int(a.max()) if len(a) else 0


def cell_fold_check(parts, cell_start, cell_end):
    """Python-side check of the cell fold `pck := natK (foldLit c ch pc)`: it is lossless iff
    every digit of pc is < 2^(16/c); `pc` is the concatenation of the parts' digit windows."""
    Xs = []
    cin = 0
    for p in parts:
        X = gen.cut_seg(p['J']['digits'], p['J']['base'], p['a'], p['n']) + cin
        Xs.append(X)
        cin = gen.part_c(0, 0) if False else cin  # carry chain is already inside check_cell
    pc = 0
    off = 0
    for p, X in zip(parts, Xs):
        pc += X << (16 * off)
        off += p['n']
    cc = choose_c(max(p.get('maxdigit', 0) for p in parts))
    ch = -(-(cell_end - cell_start) // cc)
    L = gen.ov_f(16 // cc, ch, pc, cc) + (1 << (16 * ch))
    ok = (1 <= pc) and (gen.unf_o(cc, ch, gen.part_o(L, ch)) == pc)
    return ok, cc, ch, max(p.get('maxdigit', 0) for p in parts)


def choose_c(maxdigit):
    """the fold `c` is lossless iff every digit is `< 2^(16//c)`: 16 -> 1, 8 -> 3, 4 -> 15."""
    if maxdigit <= 1:
        return 16
    if maxdigit <= 3:
        return 8
    if maxdigit <= 15:
        return 4
    if maxdigit <= 255:
        return 2
    return 1


def cell_parts(us, cell_start, cell_end, maxd):
    """OUR partition: runs of consecutive units with digit width <= maxd.

    The partition is a free choice (soundness is per-part via `IsBank`/`bankPart`); this rule
    is uniform over all cells and only bounds the kernel cost of one literal.  A part starts at
    the generated cut `a_i = tg(first integer of the run + 1) - 1` (a_0 = cell start).
    """
    for u in us:
        assert 'digits' in u

    def cut(k):
        # cut tag of the boundary integer lo_k: `max(tg lo, base of the next unit)`.
        # Low n: the tag of `lo` is far below `tg(lo+1)-1`, so the cut is the unit base (875e's
        # cell 5).  High n: consecutive integers share their tag, so the tag of `lo` itself is
        # one above the base and the digit at it travels to the next part as the carry.
        if k == len(us):
            return cell_end
        if k == 0:
            return cell_start
        lo = us[k]['lo']
        return max(tg(lo), tg(lo + 1) - 1)

    groups, i = [], 0
    while i < len(us):
        e = i + 1
        while e < len(us) and cut(e + 1) - cut(i) <= maxd:
            e += 1
        groups.append(us[i:e])
        i = e
    return groups


def plan_cell(units, TA, end, N, T, ratio=RATIO):
    """M1 path: the accepted ratio partition (used only to reproduce 875e cell 5 byte-exactly)."""
    for u in units:
        u['digits'] = unit_digits(u, N, T)
    groups = gen.plan_parts(units, ratio)
    parts = []
    for i, g in enumerate(groups):
        j = gen.join_units(g)
        a = TA if i == 0 else max(tg(g[0]['lo']), tg(g[0]['lo'] + 1) - 1)
        parts.append(dict(idx=i, units=g, J=j, a=a))
    for i, p in enumerate(parts):
        p['n'] = (parts[i + 1]['a'] if i + 1 < len(parts) else end) - p['a']
        p['c'] = 16
        p['h'] = -(-p['n'] // 16)
        p['dl'] = i != 0
        p['dh'] = i != len(parts) - 1
        last = (i == len(parts) - 1)
        if last:
            p['ok_lean'] = '(Nat.ble (Nat.succ %d) (tg (Nat.succ %d)))' % (end, p['J']['hi'])
            p['ok'] = (end + 1) <= tg(p['J']['hi'] + 1)
        else:
            p['ok_lean'] = 'true'
            p['ok'] = True
            if i == 0 and p['units'][0]['lo'] > 384:
                lo0 = p['units'][0]['lo']
                p['ok_lean'] = '(Nat.blt (Nat.succ (tg %d)) %d)' % (lo0, p['a'])
                p['ok'] = tg(lo0) + 1 < p['a']
    return parts


def parts_of_cell(us, cell_start, cell_end, maxd, last_cell=False):
    """parts with the fold `c` chosen from the actual digit size (the accepted files' 16/8/4 rule).

    In the last cell of a bank the window runs past `tg pCap4`, so its last part uses `ok = true`.
    """
    groups = cell_parts(us, cell_start, cell_end, maxd)
    parts = []
    for i, g in enumerate(groups):
        j = gen.join_units(g)
        a = cell_start if i == 0 else max(tg(g[0]['lo']), tg(g[0]['lo'] + 1) - 1)
        parts.append(dict(idx=i, units=g, J=j, a=a))
    cin = 0
    for i, p in enumerate(parts):
        last = (i == len(parts) - 1)
        p['n'] = (parts[i + 1]['a'] if not last else cell_end) - p['a']
        X = gen.cut_seg(p['J']['digits'], p['J']['base'], p['a'], p['n']) + cin
        p['maxdigit'] = _max_digit(X, p['n'])
        p['c'] = choose_c(p['maxdigit'])
        p['h'] = -(-p['n'] // p['c'])
        p['dl'] = i != 0
        p['dh'] = not last
        if last:
            if last_cell:
                p['ok_lean'] = 'true'
                p['ok'] = True
            else:
                p['ok_lean'] = '(Nat.ble (Nat.succ %d) (tg (Nat.succ %d)))' % (cell_end, p['J']['hi'])
                p['ok'] = (cell_end + 1) <= tg(p['J']['hi'] + 1)
        else:
            p['ok_lean'] = 'true'
            p['ok'] = True
            if i == 0 and p['units'][0]['lo'] > 384:
                lo0 = p['units'][0]['lo']
                p['ok_lean'] = '(Nat.blt (Nat.succ (tg %d)) %d)' % (lo0, p['a'])
                p['ok'] = tg(lo0) + 1 < p['a']
        L, cy = bank_part(p['J']['digits'], p['J']['base'], p['a'], p['n'], cin,
                          p['c'], p['h'], p['dl'], p['dh'], p['ok'])
        assert L != 0, ('bankPart failed', cell_start, i, p['n'], p['c'], p['ok'])
        cin = cy
    return parts


# ----------------------------------------------------------------------------------------
# validation (the same conditions the kernel checks in bankPart, plus the true digits)
# ----------------------------------------------------------------------------------------
def check_cell(parts, TA, end, H):
    TAGTOP = len(H) - 1
    prev = None
    ok = True
    lines = []
    for p in parts:
        cin = 0 if prev is None else part_c(prev[0], prev[1])
        L, cy = bank_part(p['J']['digits'], p['J']['base'], p['a'], p['n'], cin,
                          p['c'], p['h'], p['dl'], p['dh'], p['ok'])
        good = L != 0
        if good:
            X = unf_o(p['c'], p['h'], part_o(L, p['h'])) & low_mask(16 * p['n'])
            got = X.to_bytes(2 * p['n'], 'little')
            nn = p['n']
            seg = np.asarray(H[p['a']:min(p['a'] + nn, TAGTOP + 1)]).astype('<u2')
            if len(seg) < nn:
                seg = np.concatenate([seg, np.zeros(nn - len(seg), dtype='<u2')])
            exp = seg.tobytes()
            good = got == exp
        ok &= good
        lines.append('  part%d: a=%d n=%d h=%d dl=%s dh=%s ok=%s  %s'
                     % (p['idx'], p['a'], p['n'], p['h'],
                        'T' if p['dl'] else 'F', 'T' if p['dh'] else 'F',
                        p['ok_lean'], 'OK' if good else 'FAIL'))
        prev = (L, p['h'])
    print('\n'.join(lines))
    print('  cell digits vs true bank histogram:', 'ALL MATCH' if ok else 'FAIL')
    return ok


# ----------------------------------------------------------------------------------------
# emission: the literal declarations (same text as the accepted file, `q` prefix)
# ----------------------------------------------------------------------------------------
def emit_defs(parts, cell_id, TA, end, prefix=PREFIX):
    name = prefix + 'bp%d' % cell_id
    out = []
    for i, p in enumerate(parts):
        cin = '0' if i == 0 else '(partC %s_%d.val %d)' % (name, i - 1, parts[i - 1]['h'])
        out.append('noncomputable def %s_%d := natK (bankPart %s %d %d %s %d %d %s %s %s)'
                   % (name, i, p['J']['expr'], p['a'], p['n'], cin,
                      p['c'], p['h'], 'true' if p['dl'] else 'false',
                      'true' if p['dh'] else 'false', p['ok_lean']))
    ue = ['(unfO %d %d (partO %s_%d.val %d))' % (p['c'], p['h'], name, p['idx'], p['h'])
          for p in parts]
    ns = [p['n'] for p in parts]
    pc = prefix + 'pc%d' % cell_id
    cc = choose_c(max(p.get('maxdigit', 0) for p in parts))
    ch = -(-(end - TA) // cc)
    out.append('/-- cell %d of the bank from its parts: the digits of the tags `[%d, %d)` -/'
               % (cell_id, TA, end))
    out.append('noncomputable def %s : ℕ := %s' % (pc, gen.emit_catp(ue, ns)))
    out.append('noncomputable def %spck%d := natK (foldLit %d %d %s)' % (prefix, cell_id, cc, ch, pc))
    out.append('/-- cell %d of the bank, read from one folded literal -/' % cell_id)
    out.append('noncomputable def %spcv%d : ℕ := unfO %d %d (partO %spck%d.val %d)'
               % (prefix, cell_id, cc, ch, prefix, cell_id, ch))
    return out


def _atom(u):
    k = u['kind']
    if k == 'rowLeaf':
        return 'p6f_row 0 %d %d %d (by decide)' % (u['rho'], u['lo'], u['hi'])
    if k == 'leafS':
        return 'p6f_oct %d %d %d %d (by decide)' % (u['i'], u['leaf'] // 64, u['lo'], u['hi'])
    if k == 'blockL':
        return 'p6f_block %d %d %d %d (by decide)' % (u['e'], u['j'], u['lo'], u['hi'])
    if k == 'leafW':
        return 'p6f_word %d %d %d (by decide)' % (u['w'], u['lo'], u['hi'])
    raise ValueError(k)


def _jn(us):
    """right-nested p6f_jn over consecutive rowLeaf units (accepted shape)."""
    assert us
    if len(us) == 1:
        return _atom(us[0])
    return 'p6f_jn (%s) (%s)' % (_atom(us[0]), _jn(us[1:]))


def _w(s):
    return s if re.fullmatch(r'F\d+(\.1)?', s) else '(' + s + ')'


def _cat(parts, lo, hi):
    if hi - lo == 1:
        return 'F%d' % lo if lo == len(parts) - 1 else 'F%d.1' % lo
    mid = (lo + hi) // 2
    n = sum(p['n'] for p in parts[lo:hi])
    return 'p6f_cat %d %s %s (by decide)' % (n, _w(_cat(parts, lo, mid)), _w(_cat(parts, mid, hi)))


def pack_names(parts):
    """the p6f_* facts the generated script uses, in signature order."""
    kinds = set(u['kind'] for p in parts for u in p['units'])
    names = [n for k, n in (('rowLeaf', 'p6f_row'), ('leafS', 'p6f_oct'),
                            ('blockL', 'p6f_block'), ('leafW', 'p6f_word')) if k in kinds]
    names += ['p6f_jn', 'p6f_hi', 'p6f_up']
    names.append('p6f_bottom' if parts[0]['units'][0]['lo'] <= 384 else 'p6f_lo')
    names += ['p6f_mid', 'p6f_last', 'p6f_cat']
    return names


def proof_body(parts, cell_id, TA, end, prefix=PREFIX):
    """the text of the proof, identical in shape to the accepted file's cell block."""
    cell = prefix + 'bp%d' % cell_id
    k = len(parts)
    assert k >= 2, 'single-part cells use p6f_lo2/p6f_hi2: not implemented yet'
    pc = prefix + 'pc%d' % cell_id
    out = []
    for i, p in enumerate(parts):
        out.append('  have U%d := %s' % (i, _jn(p['units'])))
    out.append('  have A%d := p6f_hi U%d %s_%d.sound %s_%d_pos' % (k - 1, k - 1, cell, k - 1, cell, k - 1))
    for i in range(k - 2, -1, -1):
        out.append('  have A%d := p6f_up U%d %s_%d.sound %s_%d_pos A%d (by decide)'
                   % (i, i + 1, cell, i + 1, cell, i + 1, i + 1))
    lo0 = parts[0]['units'][0]['lo']
    if lo0 <= 384:
        out.append('  have B0 := p6f_bottom %d %d (by decide)' % (lo0, parts[0]['a']))
    else:
        out.append('  have B0 := p6f_lo U0 %s_0.sound %s_0_pos' % (cell, cell))
    out.append('  have F0 := p6f_mid U0 %s_0.sound %s_0_pos B0 A0 (by decide)' % (cell, cell))
    for i in range(1, k - 1):
        out.append('  have F%d := p6f_mid U%d %s_%d.sound %s_%d_pos F%d.2 A%d (by decide)'
                   % (i, i, cell, i, cell, i, i - 1, i))
    out.append('  have F%d := p6f_last U%d %s_%d.sound %s_%d_pos F%d.2 A%d (by decide)'
               % (k - 1, k - 1, cell, k - 1, cell, k - 1, k - 2, k - 1))
    out.append('  delta %s' % pc)
    out.append('  exact %s' % _cat(parts, 0, k))
    return out


def _pack_binders(names, hyps):
    return ' '.join('(%s : %s)' % (n, hyps[n]) for n in names)


def emit_proofs(parts, cell_id, TA, end, hyps, prefix=PREFIX):
    """signatures with the p6f_* statements as explicit hypotheses + the generated body."""
    cell = prefix + 'bp%d' % cell_id
    pc = prefix + 'pc%d' % cell_id
    k = len(parts)
    body = proof_body(parts, cell_id, TA, end, prefix)
    names = pack_names(parts)
    out = []
    for i in range(k):
        out.append('theorem %s_%d_pos : 1 ≤ %s_%d.val := by' % (cell, i, cell, i))
        out.append('  decide +kernel')
    out.append('theorem %s_eq %s : %s = bankSlice %d %d := by'
               % (pc, _pack_binders(names, hyps), pc, TA, end - TA))
    out.extend(body)
    out.append('theorem %spck%d_pos : 1 ≤ %spck%d.val := by' % (prefix, cell_id, prefix, cell_id))
    out.append('  decide +kernel')
    out.append('theorem %spcv%d_eq (cell_of : %s) %s : %spcv%d = bankSlice %d %d :='
               % (prefix, cell_id, hyps['cell_of'], _pack_binders(names, hyps),
                  prefix, cell_id, TA, end - TA))
    out.append('  (cell_of %spck%d.sound %spck%d_pos).trans (%s_eq %s)'
               % (prefix, cell_id, prefix, cell_id, pc, ' '.join(names)))
    return out


# ----------------------------------------------------------------------------------------
# the p6f_* lemma statements, verbatim from the accepted source, as section hypotheses
# ----------------------------------------------------------------------------------------
HYP_NAMES = ['p6f_row', 'p6f_oct', 'p6f_block', 'p6f_word', 'p6f_jn', 'p6f_hi', 'p6f_up',
             'p6f_bottom', 'p6f_mid', 'p6f_last', 'p6f_cat', 'p6f_lo', 'cell_of']


def _split_top(text):
    """split a theorem signature into (binder groups, result type)."""
    depth = 0
    groups = []
    i = 0
    while i < len(text):
        ch = text[i]
        if ch in ' \n\t':
            i += 1
            continue
        if ch in '({[':
            start = i
            depth = 1
            i += 1
            while i < len(text) and depth:
                if text[i] in '({[':
                    depth += 1
                elif text[i] in ')}]':
                    depth -= 1
                i += 1
            groups.append(text[start:i])
            continue
        break
    rest = text[i:]
    # the binder/type separator is the last top-level ':' in the remaining text
    depth = 0
    sep = -1
    for j, ch in enumerate(rest):
        if ch in '({[':
            depth += 1
        elif ch in ')}]':
            depth -= 1
        elif ch == ':' and depth == 0:
            sep = j
    assert sep >= 0, rest
    return groups, rest[sep + 1:].strip()


def extract_hypotheses(src_path):
    src = open(src_path, encoding='utf-8').read().split('\n')
    out = {}
    for name in HYP_NAMES:
        idx = None
        for i, l in enumerate(src):
            if l.startswith('theorem ' + name + ' ') or l.startswith('theorem ' + name + '{'):
                idx = i
                break
        assert idx is not None, name
        text = ''
        j = idx
        while True:
            l = src[j]
            if j == idx:
                l = l[len('theorem ' + name):]
            text += l + '\n'
            if l.rstrip().endswith(':= by') or l.rstrip().endswith(':=') or l.rstrip().endswith(':= '):
                break
            j += 1
        cut = text.rfind(':=')
        sig = text[:cut]
        groups, typ = _split_top(sig)
        pi = ' '.join(g + ' →' for g in groups) + '\n    ' + typ
        out[name] = pi
    return out


# ----------------------------------------------------------------------------------------
# checks against the accepted file
# ----------------------------------------------------------------------------------------
def accepted_cell5(path):
    src = open(path, encoding='utf-8').read().split('\n')
    defs = src[1074:1084]
    i0 = next(i for i, l in enumerate(src) if l.startswith('theorem pc5_eq '))
    i0 += 1
    i1 = next(i for i, l in enumerate(src) if l.startswith('theorem pck5_pos'))
    return defs, src[i0:i1]


def norm_tokens(lines, strip_prefix=True):
    text = '\n'.join(lines)
    if strip_prefix:
        text = text.replace('qb', 'b').replace('qp', 'p')
    return text.split()


# ----------------------------------------------------------------------------------------
# ----------------------------------------------------------------------------------------
# M2: the bank literal layer of a whole tier (standalone module)
# ----------------------------------------------------------------------------------------
ACCEPTED_SRC = os.path.join(WALK, 'src', 'Task875e5842896d193009aad8d8.lean')


def engine_subset(cap, sumseg_last):
    """875e lines 119-402 (B.1 lanes, B.2 tag, B.3 bank) with the tier edits."""
    L = open(ACCEPTED_SRC, encoding='utf-8').read().split('\n')
    e = '\n'.join(L[118:402])
    old_leafw = '(cond (Nat.blt w 170) (wordH w) (0, 4294967296))'
    assert old_leafw in e
    bound = cap // WORD + 1
    e = e.replace(old_leafw, '(cond (Nat.blt w %d) (wordH w) (0, 4294967296))' % bound)
    old_seg = 'sumSeg segExpr t len 7 21'
    assert old_seg in e
    e = e.replace(old_seg, 'sumSeg segExpr t len 7 %d' % sumseg_last)
    return e, bound, sumseg_last


def literal_helpers():
    """875e L.1: the Memo/Pm wrappers and `natK` (the literal of a number)."""
    L = open(ACCEPTED_SRC, encoding='utf-8').read().split('\n')
    i0 = next(i for i, l in enumerate(L) if l.startswith('structure LMem '))
    i1 = next(i for i, l in enumerate(L) if l.startswith('noncomputable def listK '))
    return '\n'.join(L[i0:i1])


def emit_bank_module(cap, CW, TA, cells, out_path, maxd, prefix='', log=print, data_pcap=532864747,
                     last_bank_cell=None):
    N, T, H = load_data(data_pcap)      # the atoms are valid for every integer <= their cap
    us = canonical_units(cap)
    L = open(ACCEPTED_SRC, encoding='utf-8').read().split('\n')
    segs = [k for k in range(7, 40) if 3 * (1 << k) <= cap]
    sumseg_last = segs[-1]
    assert sumseg_last == 29, segs
    eng, bound, _ = engine_subset(cap, sumseg_last)
    helpers = literal_helpers()
    B10 = '\n'.join(L[651:692])
    hyps = extract_hypotheses(ACCEPTED_SRC)

    import time as _t
    cell_parts_all = {}
    ok_all = True
    t_cells = _t.time()
    for c in cells:
        cs, ce = c * CW, (c + 1) * CW
        fus = units_of_cell(us, cs, ce)
        for u in fus:
            u['digits'] = unit_digits(u, N, T)
        parts = parts_of_cell(fus, cs, ce, maxd,
                              last_cell=(c == (last_bank_cell if last_bank_cell is not None else cells[-1])))
        okc = check_cell(parts, cs, ce, H)
        fok, fcc, fch, fmax = cell_fold_check(parts, cs, ce)
        tot = sum(p['n'] for p in parts)
        log('cell %2d: units %3d parts %2d digits %d  fold(c=%d,h=%d,maxdigit=%d) %s  %s  (%.1fs)'
            % (c, len(fus), len(parts), tot, fcc, fch, fmax, 'OK' if fok else 'FAIL',
               'OK' if okc and tot == ce - cs else 'FAIL', _t.time() - t_cells))
        t_cells = _t.time()
        ok_all &= okc and tot == ce - cs
        cell_parts_all[c] = parts
    assert ok_all, 'generation self-check failed'

    out = []
    out.append('import Mathlib.RingTheory.PowerSeries.Basic')
    out.append('import Mathlib.Data.Nat.Bitwise')
    out.append('import Mathlib.Tactic.NormNum.Prime')
    out.append('import Conjectures.Cuts.Task205278aa2a17617033c3bd76')
    out.append('')
    out.append('namespace Psi12')
    out.append('open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF')
    out.append('open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid')
    out.append('open scoped Classical')
    out.append('')
    out.append('/-! ## M2 (generated by `stage3/gencell.py`): the bank literal layer of the tier')
    out.append('')
    out.append('`pCap4 = %d`, cells of `CW = %d` digits from `TA = %d` (cells %d..%d).'
               % (cap, CW, TA, cells[0], cells[-1]))
    out.append('Each cell `c` is emitted as parts `bp<c>_<i> := natK (bankPart ...)`, the catP-tree')
    out.append('`pc<c>`, the folded literal `pck<c>` and the unfolder `pcv<c>`; the kernel recomputes every')
    out.append('literal from the joined-leaf histogram and our cuts.  The `p6f_*`/`cell_of` facts are held')
    out.append('as verbatim explicit hypotheses (M2 validates the generated script against their real')
    out.append('types; the accepted proofs of those lemmas carry over to the final file). -/')
    out.append('')
    out.append('/-- cap of the atoms of the pair term: `B / 563` -/')
    out.append('abbrev pCap4 : ℕ := %d' % cap)
    out.append('')
    out.append(eng)
    out.append('')
    out.append(B10)
    out.append('')
    out.append(helpers)
    out.append('')
    out.extend(ACC_DEFS)
    out.append('')
    def with_opts(lines):
        """`set_option X in` must go BEFORE a doc comment of the declaration it applies to."""
        res = []
        for l in lines:
            if l.startswith('noncomputable def ') or l.startswith('theorem '):
                if res and res[-1].startswith('/--'):
                    doc = res.pop()
                    res.append('set_option maxRecDepth 1000000 in')
                    res.append('set_option maxHeartbeats 400000000 in')
                    res.append(doc)
                else:
                    res.append('set_option maxRecDepth 1000000 in')
                    res.append('set_option maxHeartbeats 400000000 in')
            res.append(l)
        return res

    for c in cells:
        out.extend(with_opts(emit_defs(cell_parts_all[c], c, c * CW, (c + 1) * CW, prefix)))
        out.append('')
    for c in cells:
        out.extend(with_opts(emit_proofs(cell_parts_all[c], c, c * CW, (c + 1) * CW, hyps, prefix)))
        out.append('')
    out.append('end Psi12')
    text = '\n'.join(out) + '\n'
    open(out_path, 'w', encoding='utf-8').write(text)
    log('wrote %s  (%d lines, %d bytes)' % (out_path, text.count('\n'), len(text.encode())))
    return ok_all


def run_cells(pcap, CW, TA, maxd):
    N, T, H = load_data(pcap)
    us = canonical_units(pcap)
    cells = cells_of(pcap, CW, TA)
    print('cap %d  tg cap = %d  units = %d  cells %d..%d (%d)'
          % (pcap, tg(pcap), len(us), cells[0], cells[-1], len(cells)))
    allok = True
    for c in cells:
        cs, ce = c * CW, (c + 1) * CW
        last_cell = (c == cells[-1])
        fus = units_of_cell(us, cs, ce)
        for u in fus:
            u['digits'] = unit_digits(u, N, T)
        parts = parts_of_cell(fus, cs, ce, maxd)
        if last_cell:
            p = parts[-1]
            p['ok_lean'] = 'true'
            p['ok'] = True
        ok = check_cell(parts, cs, ce, H)
        tot = sum(p['n'] for p in parts)
        ndig = sum(p['h'] * 16 for p in parts)
        print('cell %2d: units %3d parts %2d digits %d %s  (literal bits %d)'
              % (c, len(fus), len(parts), tot, 'OK' if ok and tot == ce - cs else 'FAIL', ndig))
        allok &= ok and (tot == ce - cs)
    print('ALL CELLS:', 'OK' if allok else 'FAIL')
    return allok


def main(cmd):
    if cmd == 'bank':
        cap = int(sys.argv[2])
        CW = int(sys.argv[3])
        TA = int(sys.argv[4])
        spec = sys.argv[5]
        out = sys.argv[6]
        maxd = int(sys.argv[7]) if len(sys.argv) > 7 else 4000000
        data_pcap = int(sys.argv[8]) if len(sys.argv) > 8 else 532864747
        a, b = spec.split('-') if '-' in spec else (spec, spec)
        cells = list(range(int(a), int(b) + 1))
        last_bank_cell = int(sys.argv[9]) if len(sys.argv) > 9 else cells[-1]
        return 0 if emit_bank_module(cap, CW, TA, cells, out, maxd,
                                     data_pcap=data_pcap,
                                     last_bank_cell=last_bank_cell) else 1
    if cmd == 'cells':
        pcap = int(sys.argv[2]) if len(sys.argv) > 2 else 532864747
        CW = int(sys.argv[3]) if len(sys.argv) > 3 else 21247036
        TA = int(sys.argv[4]) if len(sys.argv) > 4 else 106235180
        maxd = int(sys.argv[5]) if len(sys.argv) > 5 else 4000000
        return 0 if run_cells(pcap, CW, TA, maxd) else 1
    pcap = 532864747
    accepted = os.path.join(WALK, 'src', 'Task875e5842896d193009aad8d8.lean')
    TA, end = 106235180, 127482216           # the accepted cell 5 window
    N, T, H = load_data(pcap)
    units, r0, r1 = units_for_window(TA, end)
    print('cell %d window [%d, %d)  units = rowLeaf %d..%d  (%d units)'
          % (CELL, TA, end, r0, r1 - 1, len(units)))
    parts = plan_cell(units, TA, end, N, T)
    print('parts: ' + ', '.join('a=%d n=%d h=%d' % (p['a'], p['n'], p['h']) for p in parts))
    ok = check_cell(parts, TA, end, H)
    assert sum(p['n'] for p in parts) == end - TA

    defs, acc_body = accepted_cell5(accepted)
    mine_defs = emit_defs(parts, CELL, TA, end)
    same_defs = all(mine_defs[i].replace('qb', 'b').replace('qp', 'p') == defs[i] for i in range(len(defs)))
    print('defs byte-exact vs accepted:', 'YES' if same_defs else 'NO')
    if not same_defs:
        for a, b in zip(mine_defs, defs):
            if a.replace('qb', 'b').replace('qp', 'p') != b:
                print('  GEN | ' + a)
                print('  ACC | ' + b)
    mine_body = proof_body(parts, CELL, TA, end)
    tp = [t.replace('qb', 'b').replace('qp', 'p') for t in norm_tokens(mine_body)]
    ap = norm_tokens(acc_body)
    print('proof token-exact vs accepted:', 'YES' if tp == ap else 'NO (%d vs %d tokens)'
          % (len(tp), len(ap)))
    if tp != ap:
        for k in range(min(len(tp), len(ap))):
            if tp[k] != ap[k]:
                print('  first diff at token %d: gen %r acc %r' % (k, tp[k], ap[k]))
                break

    if cmd in ('emit', 'all'):
        hyps = extract_hypotheses(accepted)
        lines = []
        lines.append('import Scratch.walk_probe_defs')
        lines.append('')
        lines.append('namespace Psi12')
        lines.append('open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF')
        lines.append('open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid')
        lines.append('open scoped Classical')
        lines.append('')
        lines.append('/-! ## M1 (generated by `stage3/gencell.py`): bank cell %d of Task875e, rebuilt from our data' % CELL)
        lines.append('')
        lines.append('The four `q*` declarations are our emission: the kernel recomputes each literal from the')
        lines.append('joined-leaf histogram expression and our cut arithmetic, so a wrong tree/cut fails here.')
        lines.append('The `p6f_*` / `cell_of` facts are held as verbatim section hypotheses: this file')
        lines.append('validates the generated script against their real types; M2 carries their accepted')
        lines.append('proofs.  Every `by decide` / `by decide +kernel` goal is a genuine kernel check. -/')
        lines.append('')
        lines.extend(ACC_DEFS)
        lines.append('')
        lines.extend(emit_defs(parts, CELL, TA, end))
        lines.append('')
        lines.extend(emit_proofs(parts, CELL, TA, end, hyps))
        lines.append('')
        lines.append('end Psi12')
        dst = os.path.join(SCratch_LEAN, 'walk_m1_cell5.lean')
        open(dst, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
        print('wrote', dst, '(%d lines)' % len(lines))
    return 0 if ok and same_defs and tp == ap else 1


ACC_DEFS = [
    'def p6f_unit (lo hi : ℕ) (J : ℕ × ℕ) : Prop :=',
    '  384 ≤ lo ∧ lo < hi ∧ hi ≤ pCap4 ∧ IsBank lo hi J.2 J.1 ∧ J.2 ≤ tg (lo + 1) ∧ tg (lo + 1) ≤ J.2 + 1 ∧',
    '    (hi = pCap4 ∨ hi + 1 ≤ 8388608 * (hi - lo))',
    '',
    'def p6f_below (lo a c : ℕ) : Prop :=',
    '  (∀ x ∈ roughRange 562 384 lo, tg x ≤ a) ∧ occ (roughRange 562 384 lo) tg a = c',
    '',
    'def p6f_above (hi b : ℕ) : Prop := ∀ x ∈ roughRange 562 hi pCap4, b ≤ tg x',
]


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'check'
    sys.exit(main(cmd))
