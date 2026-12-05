# Rough-fifth composite mass: correct reduction and the missing 2D switching (2026-12-06)

For `L-goldbach-red-team-a-rough-fifth-composite-mass` (~959 pts). Read-only platform work; two Lean
files compiled with standard axioms and no `sorry`; the task itself is **not** proved.

## What landed

* `LowerSieveSkeleton.lean` (348 lines, EXIT=0 / 45 s / 6.95 GB): the frozen objects defined
  verbatim, `K₃ ≥ |C| − K₁ − K₂ − K₄ − K_nsf`, and the two reductions (absolute / relative); the
  conclusion type is **definitionally equal** to the API statement.
* `BuchstabStep.lean` (302 lines, EXIT=0 / 42.5 s): the Buchstab atomic step and its Ω=3 form
  `S₃(A,z) = S₃(A,z+1) + S₂(A/p,z)` — a reusable slicing identity.

## The correction that matters

The correct reduction is the **relative** one: any positive total lower bound (the constant may be
tiny) plus relative upper bounds on the four complement classes w.r.t. `|C|`, with sum `< 1`.
Normalizing by `D·N/log²N` instead would demand a total lower bound `b ≥ 1.1` — 89 % of the true
value, which the task does not require. Anyone attacking this task should use the relative form
(the skeleton encodes it).

## Where it stops (quantified)

* `α₄` is covered by the verified `Task8d07` at `1/20 |C|` (true 0.002 — wastes 4.8 pp of margin);
* the `D(N)`-weighted total lower bound is missing 200–500 lines (the existing `RoughFifthMass`
  constant is `≤ 2.1·10⁻⁹` and has lost the `D` factor);
* **`α₁`/`α₂` relative upper bounds are missing** — this is the 2D switching upper sieve, estimated
  **6–10k lines**; the true values have `α₁+α₂+α₄+α_nsf ≈ 0.89–0.93`, leaving only **7–11 pp** of
  margin.

Also corrected: the earlier triage number `K3sf/|C| = 0.32–0.42` came from a reversed roughness
condition in `rough_mass.py`; the true value is 0.06–0.11 (the corrected enumeration matches
`PROBLEM.md`'s `|C|` values).

**Recommendation recorded: do not claim; the remaining work is the 2D switching sieve (6–10k lines)
with a 7–11 pp margin.** The two Lean files are released as reusable pieces.
