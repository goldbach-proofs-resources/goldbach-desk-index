# Stage 3 — from "the generator is exact" to "a generated cell compiles"

Stage 2 published `gen.py`, which reproduces the accepted row arithmetic and the bank literals
byte-exactly. Stage 3 asks the next question: can the generator also produce the **proof scripts**
that the kernel has to check, and do they denote the *same numbers* as the accepted file?

## M1 result: yes (2026-12-04)

| artifact | evidence |
|---|---|
| `stage3/gencell.py` | data pipeline + emitter (`check` / `emit`) |
| `stage3/walk_m1_cell5.lean` (87 lines, generated) | `EXIT=0`, 48 s, peak RSS 5.37 GB (424 MB `walk_probe_defs` import ≈23 s) |
| `stage3/walk_m1_verify.lean` (generated) | `EXIT=0`, 29 s, peak 5.06 GB; `decide +kernel` proves `qbp5_i.val = bp5_i.val`, `qpc5 = pc5`, `qpck5.val = pck5.val`, `qpcv5 = pcv5` |

The generated definitions `bp5_i / pc5 / pck5 / pcv5` are **byte-identical** to lines 1075–1084 of
the accepted `Task875e…lean`, and the proof body (`p6f_*` chain plus `cat` tree) is token-identical
to its `pc5_eq`. Independently, `gencell.py check` re-derives the bank cell from the 47,285,266 atoms
and matches all 21,247,036 decoded digits of the true histogram.

Why this matters: the per-cell proof scripts were the last ungenerated layer. M1 shows they are a
mechanical function of the same partition data, so a new tier is a *generator run*, not a proof
project. `p6f_*` appear in the M1 file as explicit hypotheses with their exact signatures (a
conditional theorem, no `axiom`, no `sorry`); the literal layer is really computed by the kernel.

## Three environment facts that cost time (record them)

1. In this Lean build a `theorem` cannot see a `section` variable that does not appear in its type
   (`example`/`def` can). Generated theorems must carry explicit binders; the accepted files do not
   use `variable` for this reason.
2. The `lemma` keyword is rejected by the parser in this build (`unexpected identifier`); only
   `theorem` / `def` / `example` parse. The accepted files use `theorem` throughout.
3. A `.olean` is only resolved under `.lake/build/lib/lean/`; importing `Scratch/walk_probe_defs`
   needs a symlink there. Setting `LEAN_PATH` before `lake env` does not work.

## Cost of the next tier (measured, not guessed)

Small tier `[1e12, 1.01e12]`, cap `1,793,965,329`: ≈17.6k lines / 1.3 MB, peak ≈7 GB, **100–130 min**
(875e's literal layer took 31 min at cap 5.33·10⁸; the cap scales by 3.36). The `M2` compile is
gated on host memory: it is started only when `free -m` reports ≥7000 MB available, single Lean
process, `flock` held for the whole run. `pgrep -x lean` is *not* a reliable gate here: the sandbox
runs each shell in its own PID namespace, so it cannot see another session's Lean.

See `RESULTS-bank-validation.md` for the bank layer and `../../WALK-GENERATOR-SPEC.md` for the
engine.


## M2: the new-tier bank literals are accepted by the kernel (2026-12-04 19:40)

* `walk_smalltier_bankA.lean` (cells 4..8, 1,015 lines / 87,688 B) — **EXIT=0, 210 s, peak 5.99 GB**,
  olean 34.7 MB. Full per-cell proofs: `bp*_pos` (`decide +kernel`), `pc*_eq`/`pck*_pos`/`pcv*_eq`
  as conditional theorems with the `p6f_*` statements as verbatim hypotheses.
* `walk_smalltier_bankB.lean` (cells 9..13, 969 lines / 116,257 B) — self-check ALL MATCH; compile
  pending (85–95 min, ~6.3 GB).
* Tier: `A0 = 1,000,002,830,352`, `B = 1,010,003,099,664`, `pCap4 = 1,793,966,429`,
  `CW = 26,563,699`, `TA = 4·CW`, `KS = 17·CW`, `NG = 47`, `WN = 12,296,720`, cells 4..13.
* Data: 158,763,133 atoms, 265,636,990 digits, all 76 parts pass the `bankPart` conditions and decode
  to the true `H` slices.

### A second layout rule, and a non-obvious failure mode

The generator had to choose the fold width **per part**: a `c`-fold is lossless iff every digit is
`< 2^(16/c)`, so the accepted files' `c = 16 → 8 → 4` switching happens exactly where the digits
reach 2/4/16 (the top part needs `c = 2`). Hard-coding `c = 16` makes `bankPart` return 0 from the
first digit ≥ 2 onward.

When the bank is split into two files, the split must be told the **global** last cell
(`last_bank_cell = 13`). Taking `cells[-1]` makes the last cell of the first half believe it is the
bank's last cell, so it emits `ok = true`; `p6f_hi` then expects the shape
`Nat.ble (succ b) (tg (succ hi))`, cannot unify it with `true`, and the failing higher-order
unification burns the elaboration recursion budget. The symptom (`maximum recursion depth`) looks
like a size problem; the cause is a wrong `ok` flag. (Raising `maxRecDepth` does not fix it: a
separate attempt with `maxRecDepth 1000000` still failed at 230 s / 7.0 GB.)

## M2 final state (2026-12-04 20:55): 8 of 10 cells kernel-verified, the rest needs a bigger box

| file | cells | state | cost |
|---|---|---|---|
| `walk_smalltier_bankA.lean` | 4..8 | **compiled, EXIT=0** | 210 s / 5.99 GB / olean 34.7 MB |
| `walk_smalltier_bankB1a.lean` | 9..11 | **compiled, EXIT=0** | 237 s / 7.40 GB RSS / 8.7 GB swap |
| `walk_smalltier_bankB1b.lean` | 12 | generated, self-check ALL MATCH, **not compiled** | est. 7.5–7.6 GB |
| `walk_smalltier_bankB2.lean` | 13 | generated, self-check ALL MATCH, **not compiled** | est. 7.7–7.8 GB, swap > 20 GB |
| `walk_smalltier_bank.lean` | 4..13 | generated, **not compiled** | est. 10–10.5 GB, needs ≥16 GB RAM |

Coverage: **212,509,592 / 265,636,990 digits = 80.0 %** of the new tier's bank digits were recomputed
by the kernel (`natK`/`bankPart`/`foldLit`) and carried through the conditional `pc`/`pck`/`pcv`
proof scripts.

**What is verified.** The new-cap engine template (`pCap4 = 1,793,966,429`, `CW = 26,563,699`,
`TA = 4·CW`, cells 4..13) and the literal layer for eight of ten cells. Four layout rules were
determined by measurement, not guesswork:

1. a `c`-fold is lossless iff every digit is `< 2^(16/c)` — so parts switch `c = 16 → 8 → 4 → 2`
   exactly where the digits reach 2/4/16, and the **cell** fold (`pck`) uses the same
   `choose_c(max digit)` rule (this is why the accepted 875e has `pck13 := foldLit 8`,
   `pck14/15 := foldLit 4`);
2. a part starts at `a_i = max (tg lo_i) (tg (lo_i+1) − 1)`; at high `n` consecutive integers share
   a tag and that digit moves to the next part through the `cin`/`partC` carry;
3. when the bank is split across files, pass the **global** last cell (`last_bank_cell = 13`);
   otherwise the last cell of a half emits `ok = true` and `p6f_hi` cannot unify;
4. `A0` must satisfy `A0 % 6 = 0` (the sieve word is aligned to 6), so the tier starts at the
   predecessor's end state `A0 = 1,000,002,830,352`, not at `10^12`.

**What stops it here.** Compile peak memory scales with the **enumerated integer interval**, not with
the cell count or the text size:

```
peak ≈ 5.5 + 2.4·(integers/1e9) + 3.5·(digits/1e9) GB
```

measured: 5.99 GB (A, 1.5e6 integers), 7.40 GB (B1a, 0.18e9), 7.56 GB (B1, 0.86e9, swap 20.5 GB
→ killed), 7.00 GB (the accepted 875e literal layer, 5.33e8). This machine (11.9 GiB + 22 GB swap)
can compile a bank module up to roughly **0.6–0.7e9 enumerated integers**. The full new tier needs
**≥12 GB available / ≥16 GB physical**.

**How to continue on a 16 GB machine.** The files already exist and pass their self-checks; the only
missing step is the compile:

```bash
bash stage3/build_file.sh Scratch/walk_smalltier_bankB1b.lean stage3/bankB1b.build.log 150
bash stage3/build_file.sh Scratch/walk_smalltier_bankB2.lean  stage3/bankB2.build.log  150
# and, if a single file is required, the 10-cell variant last:
bash stage3/build_file.sh Scratch/walk_smalltier_bank.lean  stage3/bank.build.log  200
```

The watchdog in `build_file.sh` is `available < 150 MB` or `swap used > 20 GB`; the per-file hard
stop is the third argument (minutes). Details and the M3 plan (rows / plan-grid / section-page
literals, including the interleaved `bins` shards and the 397 missing slots) are in `ROADMAP.md`.

## M3 (2026-12-05 00:05): part-level splitting takes coverage from 80.0 % to 90.0 %, and finds the hard boundary

The memory wall was attacked by splitting a **bank cell across files at part boundaries** (not by
splitting cells). Three facts make it work and were verified by compilation:

1. the carry `cin = partC <previous part>.val h` is a pure projection, so a later file can take it
   from an imported earlier file without recomputing anything;
2. `catP` is a pure function of the segments, so the cell can be assembled from parts that live in
   different modules;
3. `dl/dh/ok` are per-part flags fixed by the generator; a split point does not change them.

Cell 9 split in two compiles (`split9a` 56 s / 5.87 GB, `split9b` 49 s / 6.00 GB with the carry
imported), the assembly compiles (33 s / 5.48 GB), and the kernel proves the split result equals the
single-file definition (`PsiT9.pc9s = Psi12.pc9`, `PsiT9.pck9s.val = Psi12.pck9.val`).

**New rule: every split module needs its own namespace** — the first attempt failed because A and
B1a both defined `Psi12.pCap4`, so no file could import both. A and B1a were regenerated as
`PsiB48` / `PsiB911` and recompiled (200 s / 6.70 GB and 227 s / 7.90 GB + 8.75 GB swap).

Cell 12 (three part-chain modules, `maxd = 2e6`): m0 178 s / 7.96 GB / 10.7 GB swap, m1
1325 s / 8.06 GB / 15.3 GB swap, m2 934 s / 8.10 GB / 18.3 GB swap, assembly 29 s / 5.54 GB. The
final `walk_all.lean` (imports the three independent-namespace modules) compiles in 22 s / 4.14 GB
and proves `cells4_12_pos` (every cell's folded literal is non-zero).

**Coverage: cells 4..12 = 9 of 10 cells = 239,073,291 / 265,636,990 = 90.0 %** of the new tier's
bank digits, all recomputed by the kernel.

**Cell 13 (the true last cell, integers 8.68e8 … 1.794e9) is the boundary.** Even the minimal
2-part chain (0.233e9 integers) reached swap 20.07 GB after 69 s (peak RSS 7.86 GB) and was killed by
the watchdog; two attempts both breached the 20 GB swap budget. It is a **≥16 GB RAM** item. Its six
files (`walk_split13_m0..m4`, `_asm`) are generated, pass the data self-check, and are listed in
`ROADMAP.md §2.5` with the exact compile order.

## M4 (2026-12-05 01:15): the product layer is affordable; the last cell is the hard 16 GB boundary

Two measurements settled what M4c needs.

**A single product prototype passes.** `walk_m4_proto.lean` (81 lines) builds the real worst-case
shape — left = cell 5 digits (CW = 26,563,699 digits, ~563 atoms), right = cell 11 ++ `WN` digits of
cell 12 (CW+WN = 38.8M digits) — evaluates `pwin mhi msel left right CW 0 WN 1` on `[KS, KS+WN)`,
and `1 ≤ m4prod` passes by `decide +kernel`:

```
EXIT=0   49 s   PEAK_RSS 6,685,432 KB (6.69 GB)   PEAK_SWAP 5,683 MB   (available 8255)
```

So the 13 products cost about 3–5 minutes of kernel time together; the product literal layer is not
the obstacle.

**Cell 13 is.** `PlanOK` requires the sum window `[451,582,883, 463,879,603)` to be covered, and
`U0 = TA = 4·CW` forces `b ≥ 357,624,807`; the compiled bank only reaches `13·CW = 345,328,087`, so
M4c needs cell 13's tags `345.3M … 357.5M`. A single part of cell 13 (`maxd = 2e6` partition,
0.110e9 integers) was attempted on its own and was killed by the watchdog after 74 s:

```
WATCHDOG_KILL avail=420   swap_used=20756 MB   ELAPSED=74 s   PEAK_RSS 7.58 GB
```

So even one part of the last cell exceeds this machine's swap budget: **cell 13 (and therefore M4c's
assembly) is a ≥16 GB RAM item**, joining the pre-split B1b/B2 files in the "big machine" list.

**Two M4 constraints found by the prototype.**
1. The certificate forces the left slice to be sparse: with cell 6 (~2.2e3 atoms) as the left piece,
   the product digits exceed 2^12 and `m4prod = 0`; with cell 5 (~560 atoms) it passes. Every plan
   entry must satisfy `#left_atoms × max_right_digit < 4096`.
2. The `CfgOK` cut points are nearly forced: `w2` gives `TM ≥ 231,939,802` (so `TM = 9·CW =
   239,073,291`), `w3` gives `178,812,404 ≤ TP ≤ 206,818,092` (the only cell boundary being
   `TP = 7·CW = 185,945,893`, whose thirds `[TA,TP]` are exactly cells 4/5/6), and `u4` gives
   `UQ ≥ 251,370,011`.

**Remaining work.** M4b (plan/grid/section/page data, pure Python) is being produced; M4c's assembly
is the ≥16 GB item. The complete "what this box can do / what needs 16 GB / what needs the cut
channel" split will be published as `WORK-BOUNDARY.md`.

## M4b machine check (2026-12-05 02:15): the hand-derived plan had two errors; both fixed

A predicate evaluator (`plan4.py`) implementing `GridOK / PlanOK / OnGrid / CfgOK` from
`Task875e:709–737` was run over the hand-derived plan. It found **two real errors**:

* `pl3a`'s right slice starts at `(16−j)·CW`, not `(12−j)·CW` (the hand version made `p3a`/`g3a`
  false);
* `gridQ2` must contain `7·CW` (the quad entry `(9CW,10CW,7CW,…)`), i.e. `[7,8,9,10]·CW`.

After the fixes, **`CfgOK` reports 39/39 predicates true**. The verified plan data:
`TM = 9·CW`, `TP = 7·CW`, `HP1/HP2 = 5/6·CW`, `UQ = 10·CW`, `HQ1/HQ2 = 119,160,519/132,066,243`;
`gridB = [4..9]CW ∪ [TT] ∪ [10..12]CW`, `gridQ = [7..12]CW`, `gridQ2 = [7..10]CW`; the four lists
`pl2` (5), `pl3a` (3), `pl3b` (3), `pl4` (2) satisfy `u+a = 16·CW`, `b+u = KS+WN`,
`(v−u)+(b−a) = 65,424,118 ≤ NM` and `KS ≤ u+a+33,554,424`.

**Certificate pre-check (exact `CW×(CW+WN)` big-integer products).** `cert4.py` recomputes the
`pl2` products and tests every 16-bit digit against `2^12`:

| entry | left cell | left atoms | product max digit | < 4096 |
|---|---|---|---|---|
| 0 | 4 | 298 | **2832** | yes (1.4× margin) |
| 1 | 5 | 1185 | **2408** | yes (1.7× margin) |
| 2 | 6 | — | running (`cert4b.py`) | — |
| 3 | 7 | — | running | — |
| 4 | 8 | — | running | — |

Entries 2–4 use left cells with 4×–400× more atoms and are the real risk; if one exceeds 4096 the
fix is to move that entry's right slice down one or two cells (`a` smaller, atoms sparser) while
keeping `b+u = KS+WN`, and `gridQ/gridB` still have room.

**The trines/quads (8 entries) are not pre-checked in Python**: their right arrays are the `slQ`/`slQ2`
pair/quad sum histograms, so only M4c's product layer can test them with the kernel's `certOK`. This
is the single remaining unverified item and is labelled as such.

See `M4B-PLAN-CHECK.md`, `WORK-BOUNDARY.md` (three lists: this box / ≥16 GB / cut channel).


### pl2 certificate fully checked (2026-12-05 04:35)

All five `pl2` products were recomputed exactly and all satisfy the `certOK` digit bound:

| entry | left cell | left atoms | product max digit (< 4096) |
|---|---|---|---|
| 0 | 4 | 298 | 2832 |
| 1 | 5 | 1185 | 2408 |
| 2 | 6 | 4,916 | 2134 |
| 3 | 7 | 20,855 | 1860 |
| 4 | 8 | 102,801 | 1782 |

The margin *grows* with the number of left atoms (the products spread out), so the feared
"high-atom entries" are the safest. The 8 trines/quads remain the only unverified plan item;
they can only be tested by M4c's kernel `certOK` because their right arrays (`slQ`/`slQ2`) exist
only as products of the literal layer.
