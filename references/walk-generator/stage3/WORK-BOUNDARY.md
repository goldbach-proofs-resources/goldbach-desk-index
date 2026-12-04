# WORK BOUNDARY — what this box can do, what needs 16 GB, what needs the cut channel
(2026-12-05, after M1/M2/M3/M4a/M4b; all numbers measured on this machine)

Machine: opi-4p, 11.9 GiB RAM + 22 GB swap (disk), Lean 4.36.0, single compiler only.
Compile-budget formula (measured): `peak_GB ≈ 5.5 + 2.4·(enumerated integers/1e9) + 3.5·(digits/1e9)`;
watchdog rule for big compiles: kill only if `available < 150 MB` **or** `swap used > 20000 MB`
(an `available < 600 MB` rule killed a healthy compile at 417 MB).

## 1. Doable on this box (DONE, all `EXIT=0`)

* **M1**: `walk_m1_cell5.lean` (48 s / 5.37 GB) + `walk_m1_verify.lean` (29 s / 5.06 GB):
  bank cell 5 of Task875e regenerated from our own data, kernel equality to the accepted literals.
* **M2 / bank literal layer of the tier `pCap4 = 1,793,966,429`: 9 of 10 cells**
  `walk_smalltier_bankA` (cells 4..8, 210 s / 5.99 GB), `walk_smalltier_bankB1a` (cells 9..11,
  237 s / 7.90 GB), `walk_split12_m0/m1/m2` + `walk_split12_asm` (cell 12, 178/1325/934 s,
  7.96/8.06/8.10 GB) — 90.0% of the bank digits, plus `walk_all` (coverage theorem, 22 s).
* **M3 part-splitting mechanism**: `walk_split9a/b/asm` (56/49/33 s) with kernel
  `PsiT9.pc9s = Psi12.pc9` and `pck` equality; `gensplit.py chain` generalises it.
* **M4a rows data**: `bins_smalltier.u8` + `rows_smalltier.json`; all 3179 slots byte-identical
  to the 8 shards (independent sieve), 50 records, key window/margins measured.
* **M4 product prototype**: `walk_m4_proto.lean` — one plan product of real size,
  49 s / 6.69 GB / swap 5.68 GB ⇒ the product literal layer is *not* the bottleneck.
* **M4b plan**: `plan4.py pred` — all 39 `CfgOK` fields machine-true (after two corrections:
  `pl3a` right starts `(16-j)·CW`, `gridQ2 = [7,8,9,10]·CW`); **all five `pl2` products
  exact-checked** (`cert4.py` 0–1, `cert4b.py` 2–3, `cert4c.py` 4): max digit 2832/2408/2134/
  1860/1782, all < 4096 (the margin *grows* with the left atom count); only the 8 trines/quads
  remain kernel-check-only.
* Tools: `gencell.py`, `gensplit.py`, `plan4.py`, `cert4.py`, `m4data.py`, `guard.py`,
  `build_file.sh`, `bank_hist2.py`.

## 2. Needs a >= 16 GB machine

| item | why | measured/estimated |
|---|---|---|
| **cell 13** (cells 6..13 needed for M4c): `walk_split13p_m0` (part 0 alone, 0.110e9 integers) | swap 20,756 MB at 74 s, peak RSS 7.58 GB | killed by the watchdog; even a single part is too big |
| `walk_split13_m0..m4` (maxd=2e6 chain), `walk_split13_asm` | same | generated, self-checked |
| `walk_smalltier_bankB1b/B2` (single-file cell 12/13 alternatives) | cell 13 | generated |
| **M4c assembly**: products (13) + section/group/page literals + 50 rows + `Holds`/`RangeBoth` | products cheap (49 s each), pages/rows + 15.8k-line proof body | ~2.5-4 h kernel, peak ~8-10 GB, needs cell 13 |

## 3. Needs the cut channel to reopen

* Assembling the tier as a **submittable leaf** for `[1.0000028e12, 1.0100031e12]`: single file
  ≤ 2 MiB with the `Holds` premise supplied by the accepted predecessor (`Taskeceaf` end state);
  the community closure and the platform's compile budget apply (the accepted ceiling is
  79,552 slots per file; this tier is only **3,179 slots**, so one leaf suffices).
* If the cut channel issues `[1e12, 1.01e12]`-style tasks, the same generator gives the leaf;
  the missing piece is only the 16 GB compile of cell 13 + M4c.

## 4. What is *not* a machine limit

The mathematics (all four-term identity inputs, the `RangeBoth` transfer, the ψ bounds) is
unchanged and proved by the accepted chain; the only gaps are the two above (one cell of the
bank and the assembly), both quantified.
