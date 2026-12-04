#!/usr/bin/env python3
"""Classify the desk's AP-psi cut tasks against BMOR Theorems 1.1 and 1.9.

Input:  the /api/task JSON of the free pool (route_parent == L-goldbach-fixed-ap-bmor-psi).
Rules:
  * Theorem 1.1 (psi, x/log x): 3<=q<=1e4, x>=8e9, constant 1/840  -> task covered if its
    constant C <= 840.
  * Theorem 1.9 (psi, sqrt x): 1<=q<=1e5, x <= x2(q) (>=1e13 for q>=3), constant 1.745 sqrt x
    -> task covered if its constant C >= 1.745 and x-range within [1,1e13].
  * one-sided bounds are implied by the absolute-value bounds.
Output: counts and point sums per coverage class.
"""
import json, re, sys, collections

def norm(s): return re.sub(r'\s+', ' ', s)

def classify(s):
    s = norm(s)
    theta = bool(re.search(r'Nat\.Prime x1[1-3]', s))
    corr = 'Real.log (4 : ℝ) * √' in s
    m = re.search(r'\((\d+(?:\.\d+)?) : ℝ\) \* √', s) or re.search(r'(\d+(?:\.\d+)?) \* √', s)
    C = float(m.group(1)) if m else None
    shape = 'sqrt' if (C is not None and '√' in s) else None
    if shape is None:
        m2 = re.search(r'↑x\d / \(\((\d+) : ℝ\) \* Real\.log', s)
        shape = 'xlog' if m2 else 'other'
        C = float(m2.group(1)) if m2 else C
    qs = [int(x) for x in re.findall(r'x1 ≤ \((\d+) : ℕ\)', s)]
    qmax = max(qs) if qs else None
    lo = 0
    m = re.search(r'\(10 : ℕ\) \^ \((\d+) : ℕ\) ≤ x\d', s)
    if m: lo = max(lo, 10 ** int(m.group(1)))
    m = re.search(r'\((\d{4,}) : ℕ\) ≤ x\d', s)
    if m: lo = max(lo, int(m.group(1)))
    hi = None
    m = re.search(r'x\d ≤ \(10 : ℕ\) \^ \((\d+) : ℕ\)', s)
    if m: hi = 10 ** int(m.group(1))
    return theta, corr, shape, C, qmax, lo, hi

def main(path):
    d = json.load(open(path))
    ap = [(tid, t) for tid, t in d.items() if t.get('route_parent') == 'L-goldbach-fixed-ap-bmor-psi']
    out = []
    for tid, t in ap:
        th, corr, shape, C, qmax, lo, hi = classify(t.get('statement') or '')
        cov = None
        if shape == 'sqrt' and not corr and C is not None:
            need = 2.072 if th else 1.745
            if C >= need and (qmax is None or qmax <= 10**5) and hi is not None and hi <= 10**13:
                cov = 'thm1.9'
        if cov is None and shape == 'xlog' and C is not None and C <= 840 \
                and (qmax is None or qmax <= 10**4) and lo >= 8 * 10**9:
            cov = 'thm1.1'
        out.append(dict(id=tid, points=t.get('points'), form=('theta' if th else 'psi'),
                        shape=shape, C=C, qmax=qmax, lo=lo, hi=hi, corr=corr, covered_by=cov))
    cnt = collections.Counter(r['covered_by'] for r in out)
    pts = collections.Counter()
    for r in out: pts[r['covered_by']] += (r['points'] or 0)
    print('tasks:', len(out), dict(cnt))
    print('points:', dict(pts))
    json.dump(out, open(path.replace('.json', '-ap-coverage.json'), 'w'), indent=1)

if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else 'pool_tasks.json')
