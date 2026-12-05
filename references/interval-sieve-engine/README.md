# A reusable unconditional interval-sieve theorem in Lean (2026-12-06)

Built for the Legendre site investigation, but reusable wherever a short-interval roughness or
prime upper bound is needed. No task corresponds to it; it is released as an artifact.

## The theorem

`intervalSieve A h P hP`: the interval `(A, A+h]`, weight `1`, density `ν(d) = 1/d`, sieved by the
prime factors of a squarefree `P`. The **unconditional** theorem
(`IntervalSieveUncond.lean`, ~130 lines) is

```
#{n ∈ (A, A+h] : (n, P) = 1} ≤ h / N(P, z) + z² (1 + log z)⁴,
N(P, z) = Σ_{d | P, d ≤ z} 1 / φ(d),
```

for any interval, any `z ≥ 1`, and squarefree `P`. It is compiled with Mathlib only plus the
verified `Conjectures.TwinPrimes.CofactorTwoLinearSieve` engine, whose `OAI.Problem337.SelbergOptimal`
layer already provides an optimal Selberg upper sieve for any `BoundingSieve` — so the Selberg weight
itself needed no re-formalization.

With `P` a primorial (`Z ≥ z`), numerically `N ≈ log z` (at `z = 10⁶`: `N = 15.15`, ratio/log z
→ 1.10). Adding the standard Mertens-type input `N ≥ c log z` turns the theorem into the numeric
form `(2/c) h / log h`, and `π(I) ≤ siftedSum + Z` gives the interval prime bound.

## Receipts

| file | EXIT | time | peak RSS |
|---|---|---|---|
| `CofactorTwoLinearSieve` (verified engine, rebuilt) | 0 | 92 s | 6.27 GB |
| `IntervalSieve.lean` (skeleton + rough bound) | 0 | 46 s | 7.03 GB |
| `IntervalSieveUncond.lean` (unconditional theorem) | 0 | 49 s | 6.89 GB |

Axioms `[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Honest gap

The theorem itself is unconditional; the **numeric** `h/log h` instantiation still needs
`normalizer ≥ c log z`. The weak route (c ≈ 0.35, 250–400 lines) is identified: `μ²(d) ≥
1 − Σ_{p²|d} 1` ⇒ `Σ μ²(d)/d ≥ ¼ log z`, requiring `log_le_harmonic_floor`, `Σ_p 1/p² ≤ 3/4`, and a
re-indexing `d = p²m`. The sharp version (c ≈ 1) is another ~200 lines.

## Final state (2026-12-06)

`NormAux.lean` is also published: `harmonic_eq_sum_Ioc` (the interval form of `H_z`, handling the
`ℚ → ℝ` cast) and `telescope_inv` (the key telescoping for `Σ 1/n² ≤ 3/4`), both compiled
(EXIT=0 / 42 s / 7.24 GB / standard axioms / no `sorry`).

The numeric `h/log h` form (`interval_rough_bound_hlog`) is **not** produced: 120–200 lines remain,
all **API friction, no mathematical gap**. The exact four blockers are recorded in `REPORT.md` (R7),
with a takeover plan: block 2 via `Finset.sum_bij` / "same function on a subset" (avoiding
`sum_image` and injectivity API), block 3 via `selbergTerms ≥ 1/d` + `Squarefree.dvd_primorial` +
`primorial_dvd_primorial`, block 4 with `z = Nat.sqrt (Nat.sqrt h)`.

So the released artifact is: **the unconditional interval Selberg upper bound** (R4, usable now)
plus two reusable harmonic/telescoping lemmas, with a documented 120–200-line route to the numeric
instantiation for whoever picks it up.
