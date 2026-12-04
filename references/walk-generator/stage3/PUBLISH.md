# Publishable artifacts — walk stage3 (M1 + M2 + M3 part-splitting), 2026-12-05 00:10Z

## What is verified (all `EXIT=0`, compiled locally by the Lean kernel)

| artifact | content | cost |
|---|---|---|
| `Scratch/walk_m1_cell5.lean` | M1: bank cell 5 of Task875e rebuilt from our own data (5 parts); literal declarations + `pc5_eq` script with the accepted `p6f_*` statements as explicit hypotheses | 48 s / 5.37 GB |
| `Scratch/walk_m1_verify.lean` | kernel equalities `qbp5_i.val = bp5_i.val`, `qpc5 = pc5`, `qpck5.val = pck5.val`, `qpcv5 = pcv5` | 29 s / 5.06 GB |
| `Scratch/walk_smalltier_bankA.lean` | M2: new tier `pCap4 = 1,793,966,429`, bank cells **4..8** — all literals + generated proof scripts | 210 s / 5.99 GB |
| `Scratch/walk_smalltier_bankB1a.lean` | M2: bank cells **9..11** | 237 s / 7.40 GB (swap 8.7 GB) |

8 of the 10 cells (212,509,592 / 265,636,990 = **80.0%** of the bank digits) are kernel-verified.

## What is generated + self-checked but needs a bigger machine

| artifact | content | estimated cost |
|---|---|---|
| `Scratch/walk_smalltier_bankB1b.lean` | cell 12 | ~7.5-7.6 GB, ~30-40 min |
| `Scratch/walk_smalltier_bankB2.lean` | cell 13 (true last cell, `ok = true`) | ~7.7-7.8 GB, swap > 20 GB |
| `Scratch/walk_smalltier_bank.lean` | single file cells 4..13 | ~10-10.5 GB, ~2 h |

Each file passes the generator's data self-check (every part's `bankPart` conditions, decoded
digits == true histogram slice, and the cell-level `pck` fold round trip).

## How to continue on a >= 16 GB machine

```
python3 stage3/bank_hist2.py 1793966429          # 625 s: H_1793966429.npy + atoms_1793966429_{n,t}.bin
bash stage3/build_file.sh Scratch/walk_smalltier_bankB1b.lean stage3/bankB1b.build.log 150
bash stage3/build_file.sh Scratch/walk_smalltier_bankB2.lean  stage3/bankB2.build.log  150
```
`build_file.sh` takes the heavy lock, records RSS + swap every 5 s and kills the compile if
`available < 150 MB` or `swap used > 20000 MB`.

## Tools

* `stage3/gencell.py` — M1/M2 emitter: leaf-unit list, partition, cut rule, per-part and
  per-cell fold widths, literal declarations, generated proof scripts, data self-checks.
* `stage3/guard.py` — deliverable text guard (size, forbidden words, `set_option` forms, …).
* `stage3/bank_hist2.py` — streaming bank histogram (H + atoms on disk, peak ~1.7 GB RAM).
* `stage3/build_file.sh` — locked compile wrapper with watchdog and RSS/swap logging.
* `stage3/rows3.py` — M3 step 1: row states from the precomputed bins (shard-interleaved).

## Docs

* `stage3/RESULTS-m1.md` — M1 result + environment pitfalls.
* `stage3/RESULTS-m2.md` — M2 status, all five bugs found, final table.
* `stage3/ROADMAP.md` — §1 tier constants, §2 M2 + compile-budget formula and the box's ceiling,
  §3 M3 (rows / plan / section layer / assembly).

## The five layout rules that were *measured* (in SPEC)

1. part fold width `c`: digits must be `< 2^(16/c)` -> 16/8/4/2/1 by the largest digit.
2. cell fold width: the same rule for `pck := foldLit c ch pc` (875e: `pck13 = foldLit 8`,
   `pck14/15 = foldLit 4`).
3. part cut `a_i = max (tg lo_i) (tg (lo_i + 1) - 1)`; the digit at `tg lo_i` travels to the next
   part as the carry (`cin = partC`).
4. split modules must pass the **global** last bank cell (`last_bank_cell = 13`), else the last
   part gets `ok = true` and `p6f_hi` cannot unify (symptom: a bogus recursion-depth error).
5. compile memory is driven by the enumerated integer range:
   `peak_GB ~= 5.5 + 2.4·(int/1e9) + 3.5·(digits/1e9)`.

## M3 — part-level splitting (cells 4..12 at 100 percent, cell 13 needs 16 GB)

Mechanism: `stage3/gensplit.py chain` emits a cell as a chain of modules (each defines a
consecutive run of parts; the first `cin` of a module reads `partC` of the previous module's last
part) plus an assembly (`catP` -> `pc`, `foldLit` -> `pck`, `unfO` -> `pcv`).  Each module of the
chain has its own namespace (they all define `pCap4`/the engine).

Compiled (EXIT=0, single process, relaxed watchdog):

| module | content | time | peak RSS | peak swap |
|---|---|---|---|---|
| `walk_split9a` / `walk_split9b` / `walk_split9asm` | cell 9 split (mechanism test) | 56 / 49 / 33 s | 5.87 / 6.00 / 5.48 GB | 4.2 / 4.5 / 4.9 GB |
| `walk_split12_m0` / `m1` / `m2` | cell 12 parts 0..7 / 8..11 / 12..13 | 178 / 1325 / 934 s | 7.96 / 8.06 / 8.10 GB | 10.7 / 15.3 / 18.3 GB |
| `walk_split12_asm` | cell 12 assembly + `pck12s_pos` | 29 s | 5.54 GB | 4.4 GB |
| `walk_smalltier_bankA` (ns `PsiB48`) | cells 4..8 | 200 s | 6.70 GB | 4.9 GB |
| `walk_smalltier_bankB1a` (ns `PsiB911`) | cells 9..11 | 227 s | 7.90 GB | 8.75 GB |
| `walk_all` | coverage theorem for cells 4..12 | 22 s | 4.14 GB | 4.8 GB |

The cell-9 assembly proves by `decide +kernel` that the split-assembled cell equals the
single-file definition (`PsiT9.pc9s = Psi12.pc9`, `PsiT9.pck9s.val = Psi12.pck9.val`).

**Coverage: cells 4..12 = 9 of 10 cells = 90 percent of the bank digits (239,073,291 /
265,636,990), kernel-computed, cell folds proved non-zero.**

Cell 13 (last cell, integers 8.68e8..1.794e9): its smallest 2-part chain module was killed twice
at swap 20 GB after ~70 s (peak RSS 7.64-7.86 GB) -> **needs a >= 16 GB machine even with part
splitting**.  Ready and self-checked for that machine: `walk_split13_m0 .. m4`,
`walk_split13_asm` (and the single-file alternative `walk_smalltier_bankB2.lean`).
