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

## 3. M3 — rows, plan/grid, section/page literals, assembly

### 3.1 Row data — READY
`WS/.cache/r7/bins/full_{0..6}.bin`: raw `bins(a_k, j)` for `j < 32768`, **32768 u8 per slot**
(= 32 KiB/slot).  Verified: `full_0.bin` slot 0 is exactly `a_0 = A0 = 1,000,002,830,352`
(our independent sieve reproduces all 32768 bins, Σ = 278,058).  The 7 shards hold
`3228+2510+3276+3274+2503+2931+2402 = 20,124` slots = `[A0, A0+20124·SP) =
[1,000,002,830,352, 1,063,307,460,624)`; **shard 7 is missing**, but our tier needs only slots
`0..3178` ⊆ `full_0.bin` ✓.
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
