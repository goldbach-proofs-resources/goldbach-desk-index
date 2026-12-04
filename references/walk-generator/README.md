# Reproducing the interval certificates: a validated row generator, and where it stops

The `[10¹¹,10¹²]` ψ interval family on the desk was closed by atomising the interval and lifting
`ℕ → ℝ` (see `../interval-lift/`). Extending that family requires being able to *generate* the
atoms. These files are the reverse-engineering of that generator.

| file | what it is |
|---|---|
| `WALK-GENERATOR-SPEC.md` | 9 sections: the two engines (`Taska94` `St`/`blockStep` vs `W11b` `Holds`/`Step`/`make3`), state transition, data-flow diagram, the five generator blocks, per-line and composition-tree formats, the `gen.py` description, a cut-reopen playbook with numbers, a bit-exactness checklist, and a line-number appendix |
| `gen.py` | runnable row generator. `python3 gen.py validate` reproduces **4/4 rows byte-exactly** in 12.5 s |
| `WALK-FORENSICS.md` | the measurements: encoding density, platform limits, slot arithmetic, kernel cost |
| `PROBLEM.md` | the one page that does not work yet |

## What is validated — both halves now reproduce byte-exactly

**Rows** (`python3 gen.py validate`, 12.5 s):

```
[875e r0] a=100000612368 -> b=100201938960  u=OK v=OK  ALL-OK
[875e r1] a=100201938960 -> b=100403265552  u=OK v=OK  ALL-OK
[Psi14 r0] a=500001947664 -> b=500203274256  u=OK v=OK  ALL-OK
[Psi14 r1] a=500203274256 -> b=500404600848  u=OK v=OK  ALL-OK
```

The two 66-bit integers `(u, v)` of each record match the accepted files exactly, including the
chain `r0 → r1`. That covers `bins` (562-rough), `baseL`/`baseU` (32×128 log table),
`slope`/`ceilQuot` and `addBounds`.

**Bank literals** (`python3 gen.py bank`):

```
cell5 source lines byte-exact: YES          # Task875e lines 1075-1084, incl. pc5/pck5/pcv5
part0..part4: digits OK                     # 431712 / 4819233 / 6795302 / 6797725 / 2403064
cell5 digits vs true bank histogram: ALL MATCH   # 21,247,036 bits, 199 atoms
```

So both halves of the generator are closed: the transition arithmetic and the page-literal
chunking. The rules recovered are in spec §4.4 — the `tg` port, greedy segmentation at an integer
ratio <= 1.4995, right-nested `J` with `c = 16`, the `pc` assembly tree at `⌊k/2⌋`, and the
`dl/dh/ok` boundary rules.

Non-blocking unknowns (they change text shape or kernel speed, not the numbers): the exact value of
`R`, the binary decomposition of large `J`, the `c: 16→8→4` rule, and the `CW`/grid choice.

For a new tier only three things change: `pCap4 = ⌊B/563⌋`, the grid, and a supplement to
`tight4`/`powTop` (which only prove `B < 2^40`, `875e:2398/:2205`). Leaf geometry and the sieve
stay inside the template. Extrapolated one-shot kernel cost for `1e13` is ~884 min.

## Where it stops, and why that is a policy question

The generator removes the *construction* obstacle. What remains is budget:

- 2 MiB per file (`proof_blob.py:16`) — **not** binding, `make3`'s slot parameter is unbounded and
  the narrowest open target compresses to 1.8–1.9 MB;
- 60 min compile / 20 min kernel (`verify_proof.py`) — binding: the narrowest open interval needs
  687,398 slots against a largest-ever accepted single file of 79,552 (8.6×);
- the cut channel — **globally closed**: all 1,244 claimable tasks are `takes_cuts=false`,
  `cut_reason=cuts_closed`. Since the accepted wave *was* four premise tasks plus a 61-line
  assembly, and since assembly files already get a scaled closure budget
  (`outside-guard.mjs`: `(MAX_OUTSIDE+1)·(#listed)`), the sharding structure is legal — the premise
  tasks simply cannot be created.

So: with the cut channel reopened, `WALK-GENERATOR-SPEC.md` §7 is the recipe (36 leaves for
`[10¹²,10¹³]`, three-way top split, each leaf ≈300 KB and ≤79,552 slots, one tier handle per leaf
set, assembly 20–60 lines reusing `lift_nat_upper`), and the remaining engineering is the bank layer.
Without it, the band above `10¹²` stays budget-blocked no matter how good the generator is.

## Stage 3 (2026-12-04): the proof scripts are generated too

`stage3/` answers the next question after byte-exact literals: can the generator also emit the
per-cell **proof scripts**, and do they denote the same numbers? M1 says yes — `walk_m1_cell5.lean`
compiles (`EXIT=0`, 48 s, 5.37 GB), `walk_m1_verify.lean` proves by `decide +kernel` that the
generated `bp5_i/pc5/pck5/pcv5` equal the accepted ones, and `gencell.py check` matches all
21,247,036 decoded digits. See `stage3/README.md` for the three build quirks and the measured
100–130 min cost of the next tier.
