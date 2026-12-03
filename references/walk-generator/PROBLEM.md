# PROBLEM — why the ψ walk cannot be extended past `1e12` (handoff blocker)

Status: **blocked by construction + budget, not by mathematics and not by data exhaustion.**
Evidence: `WALK-FORENSICS.md` (full forensics), `WALK-GENERATOR-SPEC.md` (how to unblock),
`gen.py` (validated row generator).

## The blocker in one paragraph

The walk itself is generic and its data is computed from code (`W11bPairs.sieve`, wheel sieve of the
49 primes ≤ 562 — no external table can run out). The last accepted link (`Task7009fae2…lean`, Ψ14)
covers `[5.00002e11, 1.000002830352e12]` with `pCap4 = ⌊B/563⌋ = 1,776,203,961`. The four-term
identity hard-wires the validity range to `n < (pCap4+1)·563 = 1,000,002,830,605`, i.e. **the same
handle allows only 253 more integers** of `x`. Any larger `x` needs a new `pCap4 = ⌊B/563⌋`, hence a
fresh bank literal layer. The tool that generated those layers (`chain/gen/gen_final2.py`, named at
`Task875e…lean:743`) is **not in the repository**, and re-creating one literal layer for the next tier
is not cheap: the *smallest* accepted layer (Ψ12, `pCap4 = 5.33e8`) measured **1591 s = 26.5 min,
≈6.2 GB RSS** (`gen.py` is the validated row half; the bank half is spec'd in
`WALK-GENERATOR-SPEC.md §4.4`). Moreover, the delivery channel cannot carry the result:
`[1e12, 1e12√10]` needs 687,370 slot checks = **8.64× the largest accepted single file** (79,552) under
`60 min compile / 20 min kernel replay` (`verify_proof.py:25-26`), and the two task premises are
terminal (`takes_cuts=false`, `cuts=[]`, `cut_inputs=[]`; parent `cuts_closed`) so no multi-file
amortisation is possible today.

## Quantified walls (all measured or read off the sources)

1. **Cap wall** — `n < (pCap4+1)·563`; for Ψ14 `pCap4 = 1,776,203,961` ⇒ max `n = 1,000,002,830,605`;
   the accepted endpoint is `1,000,002,830,352` ⇒ **253 left**.
2. **Kernel wall for `[1e12,3.1623e12]`** — 687,370 slots vs 79,552 accepted ⇒ **8.64×**;
   for `[1e12,1e13]` 2,861,023 slots ⇒ **35.96×**.
3. **Bank wall** — literal-layer compile time grows ~linearly in `pCap4`: 26.5 min measured at
   `5.33e8` ⇒ ≈88 min at Ψ14's cap, ≈280 min at `B=3.16e12`, ≈884 min at `B=1e13` (one attempt each).
4. **Template wall** — `tight4`/`powTop_spec` (`875e:2398/:2205`, `Psi14:2561/:2368`) are proved only
   for `B < 2^40 = 1.0995e12`; `3.16e12` and `1e13` need those lemmas re-proved for `2^42`/`2^44`
   (the width budget at `875e:2394-2397` is `2.01e22` of `2.25e22` — no slack in the present text).
5. **Delivery wall** — file ≤ 2,097,152 B (`proof_blob.py:9`, `prepare_proof.py:141`); closure ≤16
   outside modules for a normal proof file (`outside-guard.mjs:170`), scaling as `17·(#listed)` for an
   assembly file (`:300`); the two existing premises are terminal.

## What would unblock it (in order)

1. publish/reconstruct the bank-literal generator (`gen_final2.py`) — the only missing piece;
2. re-enable cut issuance (or raise the per-file kernel budget ≥8.64×) so that each `≤79,552`-slot
   piece becomes its own task; a 36-leaf plan for `[1e12,1e13]` is worked out in
   `WALK-GENERATOR-SPEC.md §7`;
3. widen `tight4`/`powTop_spec` to `B < 2^43`/`2^44` (needed for `3.16e12`/`1e13`);
4. budget the compute: ≈50 h of local kernel time one-off (tier literal layers + ~37 row files).
