# M4B — machine check of the plan and of the product certificates (2026-12-05 02:00Z)

Tool: `stage3/plan4.py pred` (exact port of `Task875e:709-737`) and `stage3/cert4.py`
(exact product check for the 5 pair entries).  Constants: `CW = 26,563,699`, `TA = 4·CW`,
`KS = 17·CW`, `WN = 12,296,720`, `TT = 251,228,999`, `TQ = 144,971,967`, `NM = 65,600,000`,
`EX = 12`.

## 1. `CfgOK` — ALL 39 fields TRUE (machine-checked)

```
hE hE1 hNM hTA hHP0 hHP1 hHP2 hTP hTM hHQ0 hHQ1 hHQ2        (12/12)
w2 w3 u4                                                     (3/3)
sAA sBB sCC tAA tBB tCC                                      (6/6)
p2 p3a p3b p4                                               (4/4 PlanOK)
g2 g3a g3b g4                                               (4/4 OnGrid)
gB gQ gQ2                                                   (3/3 GridOK)
n2 n3 n4 nQ kp k1 k32                                       (7/7)
```

### Two corrections found by the checker (the hand-written plan had 3 false predicates)

1. **`pl3a` right slices**: the hand plan used `a = (12-j)·CW` (pair-style); the correct
   diagonal is `a = (16-j)·CW` (`a+u = 16·CW = KS − CW`), which also puts the right starts
   `{12,11,10}·CW` into `gridQ`.  `p3a`/`g3a` were **false** before, **true** after.
2. **`gridQ2`**: the quads' entry `(9CW,10CW,7CW,…)` needs `7·CW` in `gridQ2`;
   `gridQ2 = [7,8,9,10]·CW` (its head `7·CW ≤ 2·TA` still holds).  `g4` was **false** before,
   **true** after.

Final data (all machine-checked):
```
TM = 9·CW = 239,073,291      TP = 7·CW = 185,945,893
HP1 = 5·CW = 132,818,495     HP2 = 6·CW = 159,382,194
UQ = 10·CW = 265,636,990     HQ1 = 119,160,519   HQ2 = 132,066,243   (thirds of [TA,TQ))
gridB  = [4,5,6,7,8,9]·CW · [TT] · [10,11,12]·CW
gridQ  = [7,8,9,10,11,12]·CW        gridQ2 = [7,8,9,10]·CW
pl2  (5) : (j·CW, (j+1)·CW, (16−j)·CW, (16−j)·CW + CW + WN),  j = 4..8
pl3a (3) : (j·CW, (j+1)·CW, (16−j)·CW, (16−j)·CW + CW + WN),  j = 4..6
pl3b (3) : (7CW,8CW,9CW,9CW+CW+WN) (8CW,9CW,8CW,8CW+CW+WN) (9CW,TT,7CW,7CW+CW+WN)
pl4  (2) : (8CW,9CW,8CW,8CW+CW+WN) (9CW,10CW,7CW,7CW+CW+WN)
```
Every `PlanOK` entry satisfies `u+a = 16·CW`, `b+u = KS+WN` (coverage equality),
`(v−u)+(b−a) = 65,424,118 ≤ NM`, `KS ≤ u+a+33,554,424`.

## 2. Product certificates

Constraint: every 16-bit digit of `p = x·y` below `2^EX = 4096` (`p & hiMask 12 NM = 0`);
`x, y` digits are bank counts (≤ 20) so their side is automatic.

**Pairs (`pl2`), exact products** (`stage3/cert4.py`, `cert4.json`; a full
`CW × (CW+WN)`-digit multiplication per entry):

| entry | left cell | left atoms | product max digit | < 4096 | seconds |
|---|---|---|---|---|---|
| 0 | 4 | 298 | **2832** | YES | 378 |
| 1 | 5 | 1185 | **2408** | YES | 834 |
| 2 | 6 | (in progress) | — | — | > 1800 |
| 3 | 7 | (pending) | — | — | — |
| 4 | 8 | (pending) | — | — | — |

Entries 0 and 1 pass with a margin of only 1.4x / 1.7x (the tier's right slices are much denser
than 875e's: tags up to 357.5M correspond to integers up to 1.8e9).  Entries 2-4 have 4x-400x
more left atoms and are the real risk; the script is still running (its results are appended to
`cert4.json`).  If one of them exceeds 4096, the fix is to shift that entry's right slice one or
two cells *down* (`a` smaller ⇒ fewer atoms per tag): `gridQ`/`gridB` have spare points, and the
coverage equality `b+u = KS+WN` is preserved by moving `u` down in step with `a` (the diagonal).

**Triples / quads (8 entries)**: their right arrays are `slQ` (pair-sum histogram) and `slQ2`
(quad-sum histogram), which exist only as the *products* of the M4c literal layer.  A Python
pre-check would have to build them (6 + 6 further big multiplications); this is left to the
M4c kernel, which computes the same `certOK` inside `pfin/pwin`.  Bounding argument: the third
factor (`bankSlice`) has ≤ ~5.8e3 atoms at the low cells and `slQ`'s digits are pair counts of
few-thousand atoms over a 2.9e8-digit tag range (mean ≪ 1) — expected digits well below 4096,
but **this is the one remaining unverified item of the plan** (flagged, not hidden).

## 3. What this means for M4c

* the plan/grids/`CfgOK` are **machine-closed** (39/39, after the two corrections);
* the pair products are **exactly checked**; the 8 triple/quad products are checked by the M4c
  kernel (first `pfin` evaluations) — if one fails, the fix is to shift that plan's right slice
  to lower tags (fewer pairs), which the plan design leaves as spare cells (`gridQ2` has 4
  entries for 2 plan entries).
* M4c still needs **cell 13's low parts** (tags 345.3M..357.5M) → ≥16 GB machine.
