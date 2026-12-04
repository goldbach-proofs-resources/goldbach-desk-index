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
    a = np.load(os.path.join(HERE, 'atoms_%d.npz' % pcap))
    N = a['n']
    T = a['tag']
    H = np.load(os.path.join(HERE, 'H_%d.npy' % pcap), mmap_mode='r')
    return N, T, H


def row_leaf(rho):
    lo, hi = 192 * rho, 192 * (rho + 1)
    return dict(kind='rowLeaf', rho=rho, lo=lo, hi=hi, base=tg(lo + 1) - 1,
                expr='(tree rowLeaf 0 %d)' % rho)


def unit_digits(u, N, T):
    """Digits of the 562-rough atoms of (lo, hi] at 16-bit offsets tag - base."""
    i0 = np.searchsorted(N, u['lo'], side='right')
    i1 = np.searchsorted(N, u['hi'], side='right')
    off = T[i0:i1].astype(np.int64) - u['base']
    cnt = np.bincount(off, minlength=int(off.max()) + 1).astype('<u2')
    return int.from_bytes(cnt.tobytes(), 'little')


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
# our partition of one cell (free choice; the accepted ratio lands on the accepted cuts)
# ----------------------------------------------------------------------------------------
def plan_cell(units, TA, end, N, T, ratio=RATIO):
    for u in units:
        u['digits'] = unit_digits(u, N, T)
    groups = gen.plan_parts(units, ratio)
    parts = []
    for i, g in enumerate(groups):
        j = gen.join_units(g)                     # right-nested jn, digits, base, lo, hi
        a = TA if i == 0 else tg(g[0]['lo'] + 1) - 1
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
def emit_defs(parts, TA, end, prefix=PREFIX):
    cell = prefix + 'bp%d' % CELL
    out = []
    for i, p in enumerate(parts):
        cin = '0' if i == 0 else '(partC %s_%d.val %d)' % (cell, i - 1, parts[i - 1]['h'])
        out.append('noncomputable def %s_%d := natK (bankPart %s %d %d %s %d %d %s %s %s)'
                   % (cell, i, p['J']['expr'], p['a'], p['n'], cin,
                      p['c'], p['h'], 'true' if p['dl'] else 'false',
                      'true' if p['dh'] else 'false', p['ok_lean']))
    ue = ['(unfO %d %d (partO %s_%d.val %d))' % (p['c'], p['h'], cell, p['idx'], p['h'])
          for p in parts]
    ns = [p['n'] for p in parts]
    pc = prefix + 'pc%d' % CELL
    ch = -(-(end - TA) // 16)
    out.append('/-- cell %d of the bank from its parts: the digits of the tags `[%d, %d)` -/'
               % (CELL, TA, end))
    out.append('noncomputable def %s : ℕ := %s' % (pc, gen.emit_catp(ue, ns)))
    out.append('noncomputable def %spck%d := natK (foldLit 16 %d %s)' % (prefix, CELL, ch, pc))
    out.append('/-- cell %d of the bank, read from one folded literal -/' % CELL)
    out.append('noncomputable def %spcv%d : ℕ := unfO 16 %d (partO %spck%d.val %d)'
               % (prefix, CELL, ch, prefix, CELL, ch))
    return out


# ----------------------------------------------------------------------------------------
# emission: the proof script
# ----------------------------------------------------------------------------------------
def _atom(u):
    return 'p6f_row 0 %d %d %d (by decide)' % (u['rho'], u['lo'], u['hi'])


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
    names = ['p6f_row', 'p6f_jn', 'p6f_hi', 'p6f_up']
    names.append('p6f_bottom' if parts[0]['units'][0]['lo'] <= 384 else 'p6f_lo')
    names += ['p6f_mid', 'p6f_last', 'p6f_cat']
    return names


def proof_body(parts, TA, end, prefix=PREFIX):
    """the text of the proof, identical in shape to the accepted file's cell block."""
    cell = prefix + 'bp%d' % CELL
    k = len(parts)
    assert k >= 2, 'single-part cells use p6f_lo2/p6f_hi2: not implemented yet'
    pc = prefix + 'pc%d' % CELL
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


def emit_proofs(parts, TA, end, hyps, prefix=PREFIX):
    """signatures with the p6f_* statements as explicit hypotheses + the generated body."""
    cell = prefix + 'bp%d' % CELL
    pc = prefix + 'pc%d' % CELL
    k = len(parts)
    body = proof_body(parts, TA, end, prefix)
    names = pack_names(parts)
    out = []
    for i in range(k):
        out.append('theorem %s_%d_pos : 1 ≤ %s_%d.val := by' % (cell, i, cell, i))
        out.append('  decide +kernel')
    out.append('theorem %s_eq %s : %s = bankSlice %d %d := by'
               % (pc, _pack_binders(names, hyps), pc, TA, end - TA))
    out.extend(body)
    out.append('theorem %spck%d_pos : 1 ≤ %spck%d.val := by' % (prefix, CELL, prefix, CELL))
    out.append('  decide +kernel')
    out.append('theorem %spcv%d_eq (cell_of : %s) %s : %spcv%d = bankSlice %d %d :='
               % (prefix, CELL, hyps['cell_of'], _pack_binders(names, hyps),
                  prefix, CELL, TA, end - TA))
    out.append('  (cell_of %spck%d.sound %spck%d_pos).trans (%s_eq %s)'
               % (prefix, CELL, prefix, CELL, pc, ' '.join(names)))
    return out


# ----------------------------------------------------------------------------------------
# the p6f_* lemma statements, verbatim from the accepted source, as section hypotheses
# ----------------------------------------------------------------------------------------
HYP_NAMES = ['p6f_row', 'p6f_jn', 'p6f_hi', 'p6f_up', 'p6f_bottom', 'p6f_mid',
             'p6f_last', 'p6f_cat', 'p6f_lo', 'cell_of']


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
def main(cmd):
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
    mine_defs = emit_defs(parts, TA, end)
    same_defs = all(mine_defs[i].replace('qb', 'b').replace('qp', 'p') == defs[i] for i in range(len(defs)))
    print('defs byte-exact vs accepted:', 'YES' if same_defs else 'NO')
    if not same_defs:
        for a, b in zip(mine_defs, defs):
            if a.replace('qb', 'b').replace('qp', 'p') != b:
                print('  GEN | ' + a)
                print('  ACC | ' + b)
    mine_body = proof_body(parts, TA, end)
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
        lines.extend(emit_defs(parts, TA, end))
        lines.append('')
        lines.extend(emit_proofs(parts, TA, end, hyps))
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
