# M1 result — the bank-cell proof script regenerated from our data, compiled (2026-12-04)

## Deliverables (all in the workspace)
```
proofs/atom-hunt/walk/stage3/gencell.py          data pipeline + emitter (check / emit)
proofs/atom-hunt/walk/stage3/RESULTS-m1.md        this file
goldbach-proofs/lean/Scratch/walk_m1_cell5.lean   GENERATED file, Lean exit=0
goldbach-proofs/lean/Scratch/walk_m1_verify.lean  kernel equality vs the accepted literals, exit=0
```

## What was asked and what was done
M1: rebuild one bank cell of the accepted `Task875e` (cell 5, 5 parts) from **our own**
histogram data, and compile it on its own, without paying the bank-literal compile.

* data source: `stage3/atoms_532864747.npz` (47,285,266 atoms, n/tag) and `H_532864747.npy`;
  units/logic identical to `validate_bank.py`; nothing is copied from the accepted file except
  the *statements* of the generic `p6f_*` lemmas (see below).
* cell selection: `TA = 5*CW = 106235180`, `end = 6*CW = 127482216` (`CW = 21247036`).
* units: `rowLeaf 2..10` (the leaf-tag digit ranges `[base_r+1, base_{r+1}+1)` that intersect
  the cell window; the first/last part truncate with `dl=false`/`dh=false`).
* our partition: greedy `hi/lo <= 1.4995` over the units -> 5 parts, cuts
  `a_i = tg(lo_i+1)-1` for i>=1:
  `431712 / 4819233 / 6795302 / 6797725 / 2403064` digits (sum = CW).
* our literal declarations: `qbp5_i := natK (bankPart <jn tree> a n cin 16 h dl dh ok)`,
  `qpc5`, `qpck5`, `qpcv5` — the kernel recomputes each literal from the tree expression and
  our cuts (a wrong cut/tree fails the compile).
* our proof script: `qbp5_i_pos` (`decide +kernel`), `qpc5_eq` (`p6f_row/jn/hi/up/bottom/
  mid/last/cat` chain), `qpck5_pos`, `qpcv5_eq` (`cell_of`).
* the `p6f_*`/`cell_of` facts are **verbatim section-free explicit hypotheses** of the generated
  theorems (conditional theorems; their accepted proofs are reused in M2). No `axiom`, no `sorry`.
  The hypothesis statements are extracted mechanically from the accepted source.

## Evidence
1. `python3 stage3/gencell.py check` (7.6 s):
   * all 5 parts: `bankPart` conditions (`dl/dh/ok`, unfold round trip, carry) hold, decoded
     digits are byte-equal to the true `H` slice — **cell digits vs true bank histogram: ALL MATCH**
     (21,247,036 digits).
   * generated literal declarations are **byte-exact** vs accepted lines 1075-1084;
   * generated proof body is **token-exact** vs accepted lines for `pc5_eq`.
2. `Scratch/walk_m1_cell5.lean`: `flock` + `lake env lean --tstack=400000`:
   **EXIT=0, 48 s, peak RSS 5.37 GB** (olean 5.4 MB; import of the 424 MB
   `walk_probe_defs.olean` is ~23 s of that).
3. `Scratch/walk_m1_verify.lean`: **EXIT=0, 29 s, peak RSS 5.06 GB**, proving by `decide +kernel`
   ```
   qbp5_0.val = bp5_0.val   ...   qbp5_4.val = bp5_4.val
   qpc5 = pc5      qpck5.val = pck5.val      qpcv5 = pcv5
   ```
   i.e. our kernel-computed literals are *the same numbers* as the accepted file's literals
   (not just the same text).

## Environment facts learned (important for M2)
1. `Scratch/walk_probe_defs.olean` (defs + all literal values of 875e, built 05:29, 424 MB) is
   importable, but `lake env lean` resolves modules only under `.lake/build/lib/lean/`; a
   symlink `lean/.lake/build/lib/lean/Scratch/<mod>.olean -> ../../../../../Scratch/<mod>.olean`
   is required (prepending `LEAN_PATH` is ignored by `lake env`).
2. **`theorem` in this Lean build does not see section variables that do not occur in its type**
   (`example`/`def` do). Any helper theorem must carry its hypotheses as explicit binders —
   875e itself uses no `variable` at all. This is why the generated theorems have the
   `p6f_*` pack as explicit hypotheses.
3. The `lemma` keyword is rejected by the parser (`unexpected identifier; expected command`);
   only `theorem`/`def`/`example` exist. 875e uses `theorem` only, so M2 is unaffected.
4. Literal-compile cost is driven by the *integer range* the leaves enumerate, not by the
   number of digits: cell 5 (21.25 M digits, only the integers <= 2112) costs ~25 s of kernel
   work; the 875e probe (integers up to 5.33e8, all 11 cells) took ~31 min.

## Environment facts for whoever continues (all three bite silently)
1. **`theorem` does not see section variables that do not occur in its type** in this Lean build
   (`example`/`def` do).  Helper theorems must carry their hypotheses as explicit binders.
   Evidence: `theorem t9 : n = n := h` with `variable {n} (h : n = n)` -> `unknown identifier h`;
   the same with `example` compiles.  875e uses no `variable` at all.
2. **`lemma` is not a command** (`unexpected identifier; expected command`); use `theorem`.
3. **Module resolution only under `.lake/build/lib/lean/`**: `import Scratch.x` needs
   `lean/.lake/build/lib/lean/Scratch/x.olean` (a symlink to `Scratch/x.olean` is enough);
   prepending `LEAN_PATH` before `lake env` is ignored.
4. Extra, found while defining the next tier: the walk start must satisfy `a % 6 = 0`
   (`Task875e:2324`, the sieve word is aligned to 6), so `A0 = 1e12` is **not** a legal walk
   start; the next link starts at `Taskeceaf…`'s end `A0 = 1,000,002,830,352`.

## Next
M2: emitter for the small tier `[1e12, 1.01e12]` (cap 1,793,965,329) — defs + literals +
PART 0b/4 verbatim + generated per-cell proofs (no rows yet). Needs the lead's compile window
(est. ~2 h, peak ~7 GB: bank literals ~100 min at 3.36x the 875e cap + the PART 0b/4 proof body).
