# M4 feasibility — rows + plan + section/page for the tier, 2026-12-05 00:40Z

## M4a — DONE (data, no Lean)

`stage3/m4data.py` assembled the bins of **all 3179 slots** (`bins_smalltier.u8`, 104 MB) and the
row states (`rows_smalltier.json`).

* The `.cache/r7/bins` set is now **complete** (shard 7 appeared during the run: `full_7.bin`,
  2550 blocks).  Our independently sieved bins were cross-checked against **all 8 shards for all
  3179 slots: 0 mismatches** (slot `s+8k` = `full_<s>.bin` block `k`).
* `t1 = Σ bins` ∈ **[277,899, 278,503]** (sum 884,375,880); `t2 = Σ j·bins` ∈
  **[4,552,013,811, 4,563,521,080]**; expected density Σt1/3179/3145728 = 0.08843 ✓.
* Walk states from the accepted predecessor end state
  `Holds A0 59,267,177,206,817,862,083 59,267,178,021,332,456,153` (Psi14 = `Taskeceaf…`):
  **50 records** (49×64 + 43 slots), end state at
  `B = 1,010,003,099,664`: `l = 59,882,245,508,641,174,004`, `h = 59,882,246,323,597,189,973`.
* Exact key window read by the walk (from `x = 4*baseL a`, `y = 4*baseU a`; `w`-independent):
  `k1 ∈ [463,571,656, 463,738,547]`, `k2 ≤ 463,738,600` — i.e. **[463,571,656, 463,738,600]**,
  span 166,944.  With the file's `K0 = floor(2^24 ln A0) − 2 = 463,571,655` and
  `K1 = floor(2^24 ln B) + 2 = 463,738,601` the margins are exactly **1** on both sides
  (the generator's ±2 design).  Keys needed: **pages 1466..1486** (of 1504), i.e. **groups 45, 46**
  (of NG = 47) — section 5 (groups 40..47) is the only section whose value the walk reads.

## M4b — plan synthesis: FEASIBLE, design is small

Inputs (all decided by the tier constants): `TA = 4·CW = 106,254,796`, `CW = 26,563,699`,
`tCap4 = 3,186,441 -> TT = tg tCap4 + 2 = 251,228,999` (9.458 CW),
`qCap4 = 5,659 -> TQ = tg qCap4 + 2 = 144,971,967` (5.458 CW), `KS = 17·CW = 451,582,883`,
`WN = 12,296,720`.

Predicates (`Task875e:709-737`, all decidable, all Python-portable):
* `PlanOK KS W NM A0 U0 U1 pl`: the left pieces tile `[U0,U1)`; each `(u,v,a,b)` has
  `a+u ≤ KS+1` or `a ≤ 2·TA`; the sum window covers `KS..KS+W`; `(v-u)+(b-a) ≤ NM`;
  `KS ≤ u+a+33554424` and `u+a ≤ KS+W`.
* `OnGrid gx gy pl`: all cuts in the grids; `GridOK`: increasing, steps ≤ 2^25−8.
* `CfgOK`: `hTA`, `w2/w3/u4`, `kp`, `k1`, `k32`, `n2/n3/n4`, `nQ`, `sAA..tCC`.

The search space is tiny: every plan cut must be a cell boundary (`c·CW`, c = 4..9 within
`[TA, TT]`) or `TT`/`TQ`, and the accepted files' design is the *diagonal* one, which
generalizes: pairs use left cells `[j, j+1)` tiling `[TA, TM)` and right slices
`[r−(j−j0)·CW, r−(j−j0)·CW + WN)`; triples use the three thirds `[TA,HP1)`, `[HP1,HP2)`,
`[HP2,TP)` with `TP ≤ TT` and `TP ≥ (KS+WN) − TA − …`; quads the same with `HQ1/HQ2/TQ` and
`UQ`.  For our tier `(KS+WN)/2 = 8.73·CW`, so `TP` must be ≈ `9·CW` — i.e. `TP = 8·CW` or
`TT` (9.458 CW); the whole grid has ~6 points, so a **brute-force search over the few cut
choices** is affordable in Python (bank slices come from `H_1793966429.npy`).
Verdict: M4b is a 1-day job (port `pwin/pfull/pieceVal/vSlice/cumTab/planTot/secSum` to Python,
search the cuts, check the predicates); no mathematical obstacle identified.

## M4c — assembly: the real cost is the *product literal layer*

To be emitted (as in 875e L.3–L.11, all values computed by the kernel):
* 13 products (`pl2`: 6, `pl3a`: 3, `pl3b`: 3, `pl4`: 1) — each `pfull` multiplies a left slice
  of up to `CW = 26.5 M` digits by a right slice of `WN = 12.3 M` digits (kernel big-int
  multiplication, then a certificate `certOK`).
* sections `secT2/3/4` (6 entries), group literals `gs45, gs46` (only groups the walk reads),
  `pageLitL` for pages 1466..1486, the cumulative tables (`cumB/cumQ/cumQ2`), `bankT/bankV`
  (already available from the bank modules) and the 50 row records + `Holds` proofs.
* the proof body: 875e PART 0b/4is ~15.8k lines and only sees the instance through the
  constants, the plan data, the literal names and the row block — the adaptation is mechanical
  but large (constants, cell count 4..12, plan lists, row count 50, width codes).

**Kernel budget (unmeasured):** the bank-layer peaks were 8.0 GB; the product layer holds
13 numbers of ~(CW+WN) digits (~40 MB each) plus `pwin` intermediates — plausibly similar or
larger.  The 875e probe (which included this layer) was 26.5 min / 7.0 GB at `WN = 18.6 M`.
**Recommendation before committing to all of M4c:** compile a **one-product prototype**
(e.g. one `pl2` entry: `natK (pfull mhi msel (bankSlice u CW) (slV a WM))` with `pck`-style
`*_pos`) and measure time/peak.  If one product is ≲ 5 min / ≲ 8 GB, the full layer is
~1-2 h of kernel time and M4c can be scheduled as 2-3 windows; otherwise M4 needs the 16 GB
machine like cell 13.

**Rows / width codes:** the 50 records need a width code `code` (4 bits per slot, `w = 5 + digit`).
`w` only affects the slot's cell size; the accepted files pick, per slot, the largest `w` whose
room checks pass.  Computing it needs the page lane values, i.e. the section/page literals
(the same heavy products); this is the second half of M4c.

## What is already reusable

* `bins_smalltier.u8` + `rows_smalltier.json` (M4a, above).
* `walk_smalltier_bankA` (cells 4..8), `walk_smalltier_bankB1a` (cells 9..11),
  `walk_split12_asm` (cell 12) — the bank slices the plans read, as compiled oleans
  (`PsiB48`, `PsiB911`, `PsiB12`); cell 13 is not needed for the plan windows (they stay below
  `TT = 251 M < 345 M`).
* `gen.py` (add_bounds/row_end validated 4/4), `stage3/m4data.py`, `stage3/guard.py`,
  `stage3/build_file.sh`.

## Verdict

* M4a: **done and fully cross-checked**.
* M4b: **feasible**, ~1 day of Python work; no blocker found.
* M4c: **bounded but heavy**; the risk is the product literal layer (13 big-int products) and the
  15.8k-line proof-body adaptation.  Do the one-product prototype first (≈1 window, ≲30 min).
