#!/usr/bin/env python3
"""Split one bank cell across a CHAIN of modules (part by part) and assemble it back.

`SPLIT-FEASIBILITY.md` proves the parts of a cell are independent literals except for the carry
`cin = partC <prev part>.val h`, which can be read from an imported module.  This script emits

  * module m0: engine + `natK` + p6f defs + parts [g0),        (+ `*_pos`)
  * module mi: `import m(i-1)` + parts [gi),                  (+ `*_pos`; first cin from m(i-1))
  * assembly : `import m0 .. mk` + `pc` (catP tree) + `pck` (cell fold) + `pcv` (+ `pck_pos`)

Usage:
  python3 stage3/gensplit.py chain <cell> <maxd> <prefix> <ns> <outbase> <groups>
    <groups> = part index ranges, e.g. "0-7,8-11,12-13"  (parts from the maxd partition)
  python3 stage3/gensplit.py two <cell> <split_after> <prefix> <ns> <A> <B> <ASM> [<cmpmod> <cmpcell>]
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))

import gencell as G  # noqa: E402
import gen  # noqa: E402

SCRATCH = G.SCratch_LEAN
CAP, CW, TA = 1793966429, 26563699, 106254796


def header(out, first, ns, import_module=None):
    out.append('import Mathlib.RingTheory.PowerSeries.Basic')
    out.append('import Mathlib.Data.Nat.Bitwise')
    out.append('import Mathlib.Tactic.NormNum.Prime')
    out.append('import Scratch.%s' % import_module if import_module
               else 'import Conjectures.Cuts.Task205278aa2a17617033c3bd76')
    out.append('')
    out.append('namespace %s' % ns)
    out.append('open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF')
    out.append('open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid')
    out.append('open scoped Classical')
    out.append('')
    if first:
        out.append('/-- tier cap of the bank literal layer (this module carries the engine) -/')
        out.append('abbrev pCap4 : ℕ := %d' % CAP)
        out.append('')
        eng, _, _ = G.engine_subset(CAP, 29)
        out.append(eng)
        out.append('')
        out.append('\n'.join(open(G.ACCEPTED_SRC, encoding='utf-8').read().split('\n')[651:692]))
        out.append('')
        out.append(G.literal_helpers())
        out.append('')
        out.extend(G.ACC_DEFS)
        out.append('')


def opts(out, line):
    out.append('set_option maxRecDepth 1000000 in')
    out.append('set_option maxHeartbeats 400000000 in')
    out.append(line)


def emit_parts(out, idxs, parts, cell, prefix):
    for i in idxs:
        p = parts[i]
        cin = '0' if i == 0 else '(partC %s%d_%d.val %d)' % (prefix, cell, i - 1, parts[i - 1]['h'])
        opts(out, 'noncomputable def %s%d_%d := natK (bankPart %s %d %d %s %d %d %s %s %s)'
             % (prefix, cell, i, p['J']['expr'], p['a'], p['n'], cin, p['c'], p['h'],
                'true' if p['dl'] else 'false', 'true' if p['dh'] else 'false', p['ok_lean']))
    for i in idxs:
        opts(out, 'theorem %s%d_%d_pos : 1 ≤ %s%d_%d.val := by' % (prefix, cell, i, prefix, cell, i))
        out.append('  decide +kernel')


def gen_parts(cell, maxd):
    us = G.canonical_units(CAP)
    cs, ce = cell * CW, (cell + 1) * CW
    fus = G.units_of_cell(us, cs, ce)
    N, T, H = G.load_data(CAP)
    for u in fus:
        u['digits'] = G.unit_digits(u, N, T)
    parts = G.parts_of_cell(fus, cs, ce, maxd, last_cell=(cell == 13))
    return parts


def assembly(outbase, cell, ns, parts, mods, prefix):
    out = []
    for m in mods:
        out.append('import Scratch.%s' % m)
    out.append('')
    out.append('namespace %s' % ns)
    out.append('open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF')
    out.append('open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid')
    out.append('open scoped Classical')
    out.append('')
    names = ['%s%d_%d' % (prefix, cell, p['idx']) for p in parts]
    ue = ['(unfO %d %d (partO %s.val %d))' % (p['c'], p['h'], n_, p['h'])
          for p, n_ in zip(parts, names)]
    lens = [p['n'] for p in parts]
    cc = G.choose_c(max(p['maxdigit'] for p in parts))
    ch = -(-(CW) // cc)
    out.append('/-- cell %d assembled from the chain of part modules (`catP` over the part literals) -/' % cell)
    out.append('noncomputable def pc%ds : ℕ := %s' % (cell, gen.emit_catp(ue, lens)))
    out.append('noncomputable def pck%ds := natK (foldLit %d %d pc%ds)' % (cell, cc, ch, cell))
    out.append('noncomputable def pcv%ds : ℕ := unfO %d %d (partO pck%ds.val %d)'
               % (cell, cc, ch, cell, ch))
    opts(out, 'theorem pck%ds_pos : 1 ≤ pck%ds.val := by' % (cell, cell))
    out.append('  decide +kernel')
    out.append('')
    out.append('end %s' % ns)
    open(os.path.join(SCRATCH, outbase + '_asm.lean'), 'w').write('\n'.join(out) + '\n')


def main(argv):
    mode = argv[0]
    if mode == 'chain':
        cell, maxd, prefix, ns, outbase = int(argv[1]), int(argv[2]), argv[3], argv[4], argv[5]
        groups = [tuple(int(x) for x in g.split('-')) for g in argv[6].split(',')]
        parts = gen_parts(cell, maxd)
        print('cell %d: %d parts (maxd=%d)' % (cell, len(parts), maxd))
        assert [i for a, b in groups for i in range(a, b + 1)] == list(range(len(parts))), groups
        mods = []
        for mi, (a, b) in enumerate(groups):
            m = '%s_m%d' % (outbase, mi)
            mods.append(m)
            out = []
            header(out, first=(mi == 0), ns=ns,
                   import_module=(mods[mi - 1] if mi else None))
            emit_parts(out, list(range(a, b + 1)), parts, cell, prefix)
            out.append('')
            out.append('end %s' % ns)
            open(os.path.join(SCRATCH, m + '.lean'), 'w').write('\n'.join(out) + '\n')
            print('  wrote %s (%d parts)' % (m, b - a + 1))
        assembly(outbase, cell, ns, parts, mods, prefix)
        print('  wrote %s_asm' % outbase)
    elif mode == 'two':
        cell, split_after = int(argv[1]), int(argv[2])
        prefix, ns, modA, modB, modAsm = argv[3], argv[4], argv[5], argv[6], argv[7]
        maxd = int(argv[8]) if len(argv) > 8 else 4000000
        parts = gen_parts(cell, maxd)
        groups = [(0, split_after), (split_after + 1, len(parts) - 1)]
        argv2 = ['chain', str(cell), str(maxd), prefix, ns, modAsm,
                 ','.join('%d-%d' % g for g in groups)]
        # reuse chain but with explicit module names: simplest, write the chain then rename
        mods = []
        for mi, (a, b) in enumerate(groups):
            m = modA if mi == 0 else modB
            mods.append(m)
            out = []
            header(out, first=(mi == 0), ns=ns, import_module=(mods[mi - 1] if mi else None))
            emit_parts(out, list(range(a, b + 1)), parts, cell, prefix)
            out.append('')
            out.append('end %s' % ns)
            open(os.path.join(SCRATCH, m + '.lean'), 'w').write('\n'.join(out) + '\n')
        assembly(modAsm, cell, ns, parts, mods, prefix)
        print('wrote', modA, modB, modAsm)
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main(sys.argv[1:])
