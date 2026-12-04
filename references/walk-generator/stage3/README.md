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
