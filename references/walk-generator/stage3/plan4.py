#!/usr/bin/env python3
"""M4b: exact evaluator of the plan predicates of Task875e (B.9) for the tier, plus the
certificate pre-check of the 13 plan products.

Predicates (copied from Task875e:709-737):
  GridOK []      = True
  GridOK [_]     = True
  GridOK (a::b::r) = a < b and b <= a + 33554424 and GridOK (b::r)
  OnGrid gx gy pl = forall p in pl, p.1 in gx and p.2.1 in gx and p.2.2.1 in gy
  PlanOK KS W NM A0 U0 U1 [] = (U0 = U1)
  PlanOK KS W NM A0 U0 U1 (p::r) =
      p.1 = U0 and p.1 < p.2.1 and p.2.2.1 <= p.2.2.2 and
      (p.2.2.1 + p.2.1 <= KS+1 or p.2.2.1 <= A0) and
      KS+W <= p.2.2.2 + p.1 and
      (p.2.1 - p.1) + (p.2.2.2 - p.2.2.1) <= NM and
      KS <= p.1 + p.2.2.1 + 33554424 and p.1 + p.2.2.1 <= KS+W and
      PlanOK KS W NM A0 p.2.1 U1 r

Usage: python3 stage3/plan4.py pred
"""
import json
import sys

CW = 26563699
TA = 4 * CW
KS = 17 * CW
WN = 12296720
TT = 251228999
TQ = 144971967
NM = 65600000
EX = 12
K0 = 463571655
K1 = 463738601
GK = 261632
NG = 47
T25 = 33554424

TM = 9 * CW
TP = 7 * CW
HP1 = 5 * CW
HP2 = 6 * CW
UQ = 10 * CW
HQ1 = TA + (TQ - TA) // 3
HQ2 = TA + 2 * (TQ - TA) // 3

pl2 = [(j * CW, (j + 1) * CW, (16 - j) * CW, (16 - j) * CW + CW + WN) for j in range(4, 9)]
pl3a = [(j * CW, (j + 1) * CW, (16 - j) * CW, (16 - j) * CW + CW + WN) for j in range(4, 7)]
pl3b = [(7 * CW, 8 * CW, 9 * CW, 9 * CW + CW + WN),
        (8 * CW, 9 * CW, 8 * CW, 8 * CW + CW + WN),
        (9 * CW, TT, 7 * CW, 7 * CW + CW + WN)]
pl4 = [(8 * CW, 9 * CW, 8 * CW, 8 * CW + CW + WN),
       (9 * CW, 10 * CW, 7 * CW, 7 * CW + CW + WN)]
gridB = [4 * CW, 5 * CW, 6 * CW, 7 * CW, 8 * CW, 9 * CW, TT, 10 * CW, 11 * CW, 12 * CW]
gridQ = [7 * CW, 8 * CW, 9 * CW, 10 * CW, 11 * CW, 12 * CW]
gridQ2 = [7 * CW, 8 * CW, 9 * CW, 10 * CW]


def grid_ok(g):
    for a, b in zip(g, g[1:]):
        if not (a < b and b <= a + T25):
            return False, (a, b)
    return True, None


def on_grid(gx, gy, pl):
    for i, p in enumerate(pl):
        if not (p[0] in gx and p[1] in gx and p[2] in gy):
            return False, (i, p)
    return True, None


def plan_ok(U0, U1, pl, KS=KS, W=WN, NM=NM, A0=2 * TA):
    """exact recursion of Task875e:709; `A0` here is the plan's dummy lower bound (= 2*TA)."""
    cur = U0
    log = []
    for i, p in enumerate(pl):
        u, v, a, b = p
        cond = (cur == u)
        cond = cond and u < v and a <= b
        cond = cond and ((a + u <= KS + 1) or (a <= A0))
        cond = cond and (KS + W <= b + u)
        cond = cond and ((v - u) + (b - a) <= NM)
        cond = cond and (KS <= u + a + T25) and (u + a <= KS + W)
        log.append((i, (u, v, a, b), cond, dict(eq=cur == u, au=a + u, bu=b + u,
                                                width=(v - u) + (b - a),
                                                ks_le=KS <= u + a + T25,
                                                au_le=u + a <= KS + W)))
        if not cond:
            return False, log
        cur = v
    return cur == U1, log


def cfg_ok():
    out = {}
    out['hE'] = EX <= 13
    out['hE1'] = 1 <= EX
    out['hNM'] = NM <= 67108864
    out['hTA'] = TA <= 106254799          # tg 563 - 1
    out['hHP0'] = TA <= HP1
    out['hHP1'] = HP1 <= HP2
    out['hHP2'] = HP2 <= TP
    out['hTP'] = TP <= TT
    out['hTM'] = TA <= TM
    out['hHQ0'] = TA <= HQ1
    out['hHQ1'] = HQ1 <= HQ2
    out['hHQ2'] = HQ2 <= TQ
    out['w2'] = KS + WN <= 2 * TM
    out['w3'] = KS + WN <= 2 * TP + TA
    out['u4'] = KS + WN <= UQ + 2 * TA
    for name, x in (('sAA', HP1 - TA), ('sBB', HP2 - HP1), ('sCC', TP - HP2),
                    ('tAA', HQ1 - TA), ('tBB', HQ2 - HQ1), ('tCC', TQ - HQ2)):
        out[name] = 2 * x <= NM
    out['p2'], l2 = plan_ok(TA, TM, pl2)
    out['p3a'], l3a = plan_ok(TA, TP, pl3a, A0=2 * TA)
    out['p3b'], l3b = plan_ok(TP, TT, pl3b, A0=2 * TA)
    out['p4'], l4 = plan_ok(2 * TA, UQ, pl4, A0=2 * TA)
    out['g2'], _ = on_grid(gridB, gridB, pl2)
    out['g3a'], _ = on_grid(gridB, gridQ, pl3a)
    out['g3b'], _ = on_grid(gridB, gridQ, pl3b)
    out['g4'], _ = on_grid(gridQ2, gridQ2, pl4)
    okB, _ = grid_ok(gridB)
    okQ, _ = grid_ok(gridQ)
    okQ2, _ = grid_ok(gridQ2)
    out['gB'] = okB and gridB[0] <= TA and TM in gridB
    out['gQ'] = okQ and gridQ[0] <= 2 * TA
    out['gQ2'] = okQ2 and gridQ2[0] <= 2 * TA
    out['n2'] = len(pl2) * 2 ** EX <= 65536
    out['n3'] = (len(pl3a) + 3 * len(pl3b)) * 2 ** EX <= 65536
    out['n4'] = len(pl4) * 2 ** EX <= 65536
    out['nQ'] = 9 * 2 ** EX <= 65536
    out['kp'] = KS + 8 <= K0
    out['k1'] = K1 + 8 < KS + NG * GK
    out['k32'] = KS + WN <= 4294967296
    return out, dict(p2=l2, p3a=l3a, p3b=l3b, p4=l4)


def main(cmd):
    if cmd == 'pred':
        out, logs = cfg_ok()
        bad = [k for k, v in out.items() if not v]
        print('CfgOK fields: %d, false: %s' % (len(out), bad if bad else 'none'))
        for k, v in out.items():
            print('  %-5s %s' % (k, 'true' if v else 'FALSE'))
        for name, log in logs.items():
            print('plan %s: %d entries' % (name, len(log)))
            for (i, p, cond, d) in log:
                print('  [%d] %s cond=%s %s' % (i, p, cond, d))
        return 0 if not bad else 1
    raise SystemExit('usage: plan4.py pred')


if __name__ == '__main__':
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else 'pred'))
