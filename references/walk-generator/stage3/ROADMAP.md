# ROADMAP — from the M2 bank layer to a complete `[1e12, 1.01e12]` leaf file

Status 2026-12-04.  Companion of `RESULTS-m1.md`, `RESULTS-m2.md`, `NEXT.md`,
`WALK-GENERATOR-SPEC.md`.

## 1. The tier (corrected: the walk start must be `≡ 0 (mod 6)`)

`Task875e:2324`: *slot `(a, a+3145728]`, `a = A0 + 3145728*s`, `a % 6 = 0`* — the sieve word is
aligned to a multiple of 6, so a link's `A0` **cannot be `1e12`** (`1e12 % 6 = 4`).  The start is
the predecessor's end state `Taskeceaf…` (Ψ14): `A0 = 1,000,002,830,352` (`/6` integer), and the
first slot-grid `B ≥ 1.01e12` is
```
A0 = 1,000,002,830,352
B  = A0 + 3179·3145728 = 1,010,003,099,664      (>= 1.01e12)
pCap4 = floor(B/563)  = 1,793,966,429            ((pCap4+1)·563 = 1,010,003,100,090 > B)
tCap4 = 3,186,441      qCap4 = 5,659
K0    = 463,571,657    K1 = 463,738,599          (base72 >> 48; the file's K0 = that − 2)
tg(pCap4) = 357,483,799
```
Layout (the Ψ14-compatible one, checked below): `CW = 26,563,699`, `TA = 4·CW = 106,254,796`
(`TA ≤ tg 563 − 1 = 106,254,799`, margin 3), `KS = 17·CW = 451,582,883` (`KS + 8 ≤ K0`),
`NG = 47` (`K1 + 8 < KS + NG·261632`), `WN = NG·261632 + 16 = 12,296,720`, cells **4 … 13**
(10 cells; cell 13 extends past `tg pCap4`, so it is the last cell and uses `ok = true`).
Alternative (Ψ12-style) `CW = 21,247,036`, `TA = 5·CW` is *not* compatible with `KS ≈ K0`.

## 2. M2 — bank literal layer (what this round builds)

* file `Scratch/walk_smalltier_bank.lean`: header + `pCap4` + 875e's B.1/B.2/B.3 engine
  (284 lines, verbatim except `leafW` bound 170→571 and `bankSlice` segments 7..21→7..29) +
  B.10 `bankPart` layer + L.1 `natK` + the 10 cells (parts `bp<c>_<i>`, `pc<c>`, `pck<c>`,
  `pcv<c>`) + `*_pos` (`decide +kernel`) + `pc*_eq`/`pcv*_eq` with the `p6f_*` lemma statements
  as verbatim explicit hypotheses (conditional; the accepted proofs carry over to the final file).
* ~10 cells, ~70 parts, ~950 lines / ~90 KB.
* data: `bank_hist2.py 1793966429` (streamed: H 1.43 GB + atoms 2.05 GB on disk, peak ~1.7 GB
  RAM, ~12 min) then `gencell.py bank …` (~10-15 min, all parts validated against the true H).
* generation self-check: all 10 cells / 76 parts validated against the true `H` (265,636,990
  digits, ALL MATCH).  Emitted as **two modules** (`bankA` cells 4..8, `bankB` cells 9..13,
  791 + 769 lines) to halve the compile peak.
* **compile: A ~3-6 min / ~6.1 GB; B ~85-95 min / ~6.3 GB** (kernel enumerates the 562-rough
  integers up to the new cap: 3.37× the 875e cap, whose literal layer measured 26.5-31 min).
  A single file with all 10 cells would be ~100-110 min / **7.3-7.6 GB** (the final M3 assembly
  will have to face that unless it is split too).
* this is the only *unknown-cost* piece of the tier; everything else below is line-work.

### 2.4 Compile-budget formula and this machine's hard ceiling (measured 2026-12-04)

Measured points (lean peak RSS, single process, 11.9 GiB box, ~3.9 GB baseline, 22 GB swap):

| module | cells | enumerated integers | digits | peak RSS | result |
|---|---|---|---|---|---|
| `bankA` | 4..8 | 1.5e6 | 133 M | **5.99 GB** | EXIT=0, 210 s |
| 875e probe (accepted tier) | 5..15 | 5.33e8 | 234 M | **7.00 GB** | EXIT=0, 26.5 min |
| `bankB1` | 9..12 | 0.86e9 | 106 M | **7.56 GB** | watchdog kill at swap 20.5 GB (36 min) |
| `bankB1a` | 9..11 | 0.18e9 | 80 M | **7.40 GB** (swap 8.7 GB) | EXIT=0, 237 s (after the cell-fold fix) |

**Budget formula** (fit; the driver is the *integer range enumerated by the kernel*, i.e. the
leafW/page histograms it evaluates, not the literal volume):
```
peak_GB  ~=  5.5  +  2.4 * (enumerated integers / 1e9)  +  ~3.5 * (digits / 1e9)
```
**Ceiling of this box:** the accepted tier (5.33e8 integers -> 7.0 GB) is the largest *measured
success*; 0.86e9 integers already needs swap > 20 GB.  The practical ceiling is therefore
**~0.6-0.7e9 enumerated integers per compiled module**.
Consequences for the small tier (`pCap4 = 1,793,966,429`):
* cell 13 alone (0.93e9 integers) ~= **7.7-7.8 GB**, swap > 20 GB -> **not compilable here**;
* the complete bank layer (1.79e9 integers, 266 M digits) ~= **10-10.5 GB** -> needs
  **>= 12 GB available or >= 16 GB physical RAM**; this box is short by ~2.5 GB physical /
  ~1.8 GB available.
So M2 delivers **A (cells 4..8) and B1a (cells 9..11) compiled — 8 of 10 cells, 80.0% of the
bank digits — and B1b/B2 generated + self-checked but not compiled** (`B1` and the first `B1a`
attempt documented above; the second B1a, after the cell-fold fix, passed in 237 s).

**How to continue on a 16 GB machine** (files already generated, self-check ALL MATCH):
```
# 1. copy proofs/atom-hunt/walk/stage3/{gencell.py,build_file.sh} and the tier data
#    (H_1793966429.npy + atoms_1793966429_{n,t}.bin) or regenerate: python3 stage3/bank_hist2.py 1793966429
# 2. compile in this order (each is independent; ~96 s/GB of import overhead at the start):
bash stage3/build_file.sh Scratch/walk_smalltier_bankA.lean   stage3/bankA.build.log   150
bash stage3/build_file.sh Scratch/walk_smalltier_bankB1a.lean stage3/bankB1a.build.log 150
bash stage3/build_file.sh Scratch/walk_smalltier_bankB1b.lean stage3/bankB1b.build.log 150
bash stage3/build_file.sh Scratch/walk_smalltier_bankB2.lean  stage3/bankB2.build.log  150
# (single-file variant, only on a >= 16 GB box: walk_smalltier_bank.lean, ~10 GB / 2 h)
```
Each `build_file.sh` run must have the machine to itself; the watchdog may be kept at
`available < 150 MB or swap used > 20 GB` (see SPEC).

## 3. M3 — rows, plan/grid, section/page literals, assembly

### 3.1 Row data — READY
`WS/.cache/r7/bins/full_{0..6}.bin`: raw `bins(a_k, j)` for `j < 32768`, **32768 u8 per slot**
(= 32 KiB/slot).  **The shards store the slots interleaved**: file `s`, block `k` is slot
`s + 8k` (verified: full\_0's block 1 is byte-identical to `gen.rough_bins(A0 + 8·SP)`; block 0 =
`a_0 = A0 = 1,000,002,830,352`).  Per file: 3228/2510/3276/3274/2503/2931/2402 blocks, 20,124
blocks in total.
**Shard 7 is missing** ⇒ of our `slots 0..3178` the **397 slots with `i % 8 == 7`**
(`7, 15, …, 3175`) have no stored bins.  M3 fills them with `gen.rough_bins(A0 + i·SP)` (3.1 M
integer sieve per slot, ~0.3 s / ~50 MB, ~2 min total) and reads the rest from `full_{i%8}.bin`
at block `i//8`.  Any wrapper/window whose *slot index* set includes a `i%8==7` slot is covered
by that same fill; the row state of every one of the 3179 slots is therefore available (the
`stage3/rows3.py` script is the reference implementation and cross-checks a sample of slots
against the independent sieve).
`t1 = Σ_j bins`, `t2 = Σ_j j·bins`; `row_end` is `gen.py` PART A (validated 4/4 against the
accepted rows).  Width codes `w` need the page handle (3.2), so rows are emitted *after* the
page layer (or with `w` fixed by iterating).

### 3.2 The missing piece — plan/grid synthesis
`pl2/pl3a/pl3b/pl4`, `gridB/gridQ/gridQ2`, `TM/TP/HP1/HP2/HQ1/HQ2/UQ` are a *design* over the
keys the walk actually reads (`l..l+len` from the row states), constrained by the decidable
`PlanOK/OnGrid/GridOK`, `CfgOK` (875e B.9).  This is what the absent `chain/gen/gen_final2.py`
did.  For our tier the key window is only `[463,571,657, 463,738,599)` (**166,942 keys**,
1/71 of Ψ12's), so the plan layer is *small*: a search over cut points in units of `CW`/the
tag grid should find it (candidate cut points: cell boundaries `c·CW`, `TT = tg tCap4 + 2`,
`TQ = tg qCap4 + 2`; check `PlanOK/OnGrid/CfgOK` in Python, then replay in Lean by `decide`).
Estimated work: 1-2 days of tooling, ~200-400 lines of generator; output ~40 lines of data.

### 3.3 Section / page literals (cheap once 3.2 exists)
`secT2/3/4` (`⌈NG/8⌉ = 6` entries), `gs0..gs46` (47 group-state literals), `pageLitL`
(828 pages computed where read).  Kernel cost small (pages = 8192 lanes × 96 bits, arithmetic
only).  ~60-100 lines of generated text.

### 3.4 Rows and the walk
50 records (`3179/64 = 49.7` → 50), 50 `r<i>` lines + 2 `wk` + 1 `walk` + `endState`/`range`
lines (~60 lines).  Row end states: seconds (bins precomputed).  Width codes: need 3.2 + page
handle; `cells`/`slot` are in the engine block (verbatim).

### 3.5 Assembly and the public theorem
`PART 0b/4` of 875e is **verbatim reusable** (~15.8k lines): it only sees the instance through
the constants and the literal/lemma names; the L.22 bank-cell block is replaced by our generated
one, and the final `rows → wk* → walk* → endState4/range4` block is replaced by ours (50 rows).
Final file estimate: **~17.8k lines / ~1.4 MB** (fits the 2 MiB cap), closure unchanged
(Mathlib + `Task205278`).
Compile estimate for the complete file: **~2-2.5 h, peak ~7.5-8 GB** (bank literals ~1.7 h +
proof body ~20-40 min), i.e. one window per attempt; the M2 module can be kept as a separate
module for re-use, but the deliverable is a single file.

### 3.6 Remaining risk for the *conditional* public theorem
The tier file proves `Holds A0 lo hi → RangeBoth A0 B` (or `RangeBoth` over `[A0,B]` given the
predecessor's `Holds A0 …`).  The compiler side of the platform's premises is the lead's
assembly; nothing in our tier file depends on it.

## 4. If the cut channel reopens: `[1e12, 3.16e12]`

* row data: 687,369 slots; only 20,124 slots (2.9%) are in `.cache/r7` → the 8-shard sieve job
  of `WALK-TIER-DATA-SPEC §B` must be re-run (~2.1 h on 8 cores, ~710 MB-96 MB depending on the
  compact 140 B/slot form).
* one tier bank layer for `pCap4 = floor(3.16e12/563) = 5,616,834,209` (usable by *all* leaf
  files of that tier since a larger `pCap4` only weakens the bound): **~280 min / ~8 GB**
  (linear extrapolation of the measured 26.5 min at 5.33e8), plus the `leafW`/`segExpr` template
  edits (bound 170→1787, segments 7..21→7..31) and `tight4/powTop` widening (`B < 2^40` today;
  3.16e12 needs `2^42`).
* 9 row files at the accepted ceiling (79,552 slots): each ~17.8k lines, bank-free (imports the
  tier bank module), compile ~20-40 min each ⇒ **~6-8 h of kernel time one-off** + the M3 tooling.
* 36-leaf plan of `WALK-GENERATOR-SPEC §7` would cut the row files further (closure ≤16).

## 5. Machine-time budget (one-off, this machine)
| item | time | peak |
|---|---|---|
| M2 bank layer (10 cells, cap 1.79e9) | 100-130 min | 7-8 GB |
| M3 tooling (plan search, rows, page literals) | 1-2 days of work | — |
| M3 compile (full leaf file) | 2-2.5 h | 7.5-8 GB |
| big tier bank layer (5.6e9) | ~280 min | ~8 GB |
| big tier rows data (8 shards) | ~2.1 h | 8×100 MB bitmaps |
| big tier 9 row files | 3-6 h | 7-8 GB each |

### 2.5 Part-level splitting (2026-12-05): cells 4..12 done, cell 13 needs 16 GB

When a cell is too big for one compile, its **parts** can be spread over a chain of modules:
each module defines a consecutive run of parts (`bp<c>_<i> := natK (bankPart ... cin ...)`), the
first part of module `i+1` takes its `cin` from the last part of module `i` (cross-file
`partC`), and an assembly module loads the chain and builds `pc` with `catP`, `pck` with
`foldLit`, `pcv` with `unfO` (`stage3/gensplit.py`).  Requirements: every module of the chain uses
its **own namespace** (all of them define `pCap4`/the engine), and the assembly must know the
cell's part list (c/h per part, `last_bank_cell`).

Measured (single process, relaxed watchdog):
`walk_split12_m0` 178 s / 7.96 GB / swap 10.7 GB; `m1` 1325 s / 8.06 / 15.3; `m2` 934 s /
8.10 / 18.3; assembly 29 s / 5.54.  Cell 9 split: 56 s / 49 s / 33 s (cross-file equality proved
by `decide +kernel` against the single-file `pc9`).
Cell 13's smallest 2-part slice was killed twice at swap 20 GB after ~70 s ⇒ cell 13 needs
`>= 16 GB` physical memory even with part splitting; the six files are generated and
self-checked (`walk_split13_m0..m4`, `walk_split13_asm`).
