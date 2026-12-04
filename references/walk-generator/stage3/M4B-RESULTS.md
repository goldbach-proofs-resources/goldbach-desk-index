# M4b status — plan design done (hand-checked), Python automation partial (2026-12-05)

* `M4-PLAN.md`: complete cut choice (`TM = 9CW`, `TP = 7CW`, `HP1/HP2 = cells 5/6`,
  `UQ = 10CW`, `HQ1/HQ2` thirds of `[TA,TQ)`), the four plan lists, the grids, the
  section/group/page mapping (pages 1466..1486, groups 45/46, section 5) and the 50-record
  `Holds` skeleton.
* All `CfgOK` inequalities were checked by hand against the forced-cut arithmetic; the
  `PlanOK` implications (`a+u = 16CW <= KS+1`, `b+u = KS+WN`, `(v-u)+(b-a) <= NM`, ...) hold
  entry by entry; `GridOK` holds because cuts are one `CW` apart.
* Certificate: the real-size prototype passes (49 s); the density analog of the accepted
  dense-left entry has product max digit 10 (< 4096).  A full Python check of all 13 entries
  needs 13 big-int multiplications (~5 min each) — left to the M4c Lean kernel plus a
  pre-filter.
* **Not done yet**: the automated `GridOK/PlanOK/OnGrid/CfgOK` evaluator in
  `stage3/plan4.py` (the predicates are fully specified in `Task875e:709-737`), and the
  section/page *literal* values (they need the M4c product literals).

## What M4c needs on a >= 16 GB machine (file / time list)

| step | file(s) | est. |
|---|---|---|
| cell 13 low parts (tags 345.3..357.5M) | `walk_split13_m0/m1/m2` (single-part variants) | 3 x 10-20 min |
| product literals (13 entries) | one new module (like `walk_m4_proto`) | 5-15 min |
| section/group/page literals + `bankT/bankV/slVV` | literal-layer module | 30-60 min |
| 50 rows + `Holds`/`RangeBoth` proof body | assembly file (~17k lines) | 1-2 h |
| **total** | | **~2.5-4 h of kernel time, peak ~8-10 GB** |
