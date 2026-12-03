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

## What is validated

```
python3 gen.py validate
[875e r0] a=100000612368 -> b=100201938960  u=OK v=OK  ALL-OK
[875e r1] a=100201938960 -> b=100403265552  u=OK v=OK  ALL-OK
[Psi14 r0] a=500001947664 -> b=500203274256  u=OK v=OK  ALL-OK
[Psi14 r1] a=500203274256 -> b=500404600848  u=OK v=OK  ALL-OK
```

The two 66-bit integers `(u, v)` of each record match the literals in the accepted files exactly,
**including the chain `r0 → r1`**. That covers `bins` (562-rough), `baseL`/`baseU` (a 32×128 log
table), `slope`/`ceilQuot` and `addBounds` — every arithmetic component of the transition. What is
*not* done is the bank-literal layer (spec §4.4): the chunking that turns page data into the
`pageLitL` argument of `make3`. The spec describes it; the code stops short of it, and the first
step before any new tier must be to reproduce one `cell` of `875e`'s `pc5` byte-exactly.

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
