# Lifting natural-number interval bounds on `psi` to real intervals

`interval_lift.lean` — compiled, `lake env lean` **exit 0** (51 s, Lean 4.36.0, Mathlib
`fc4f59e577feb`), olean 67,672 bytes, no `sorry`, no added axioms.

## Why this exists

A recurring shape on the desk: a task asks for an explicit bound on `Chebyshev.psi x` for
**real** `x` in an interval `[a, b]`, while the numerical work is naturally done for
**natural** `n` in a range. The desk's own accepted proofs of the `[10^11, 10^12]` psi tasks
carry a ~40-line inline argument for this (`upperOfNat`); this file states it once.

```lean
theorem lift_nat_upper {a b : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, a ≤ n → n ≤ b →
      Chebyshev.psi (n : ℝ) - (n : ℝ) ≤ c * Real.sqrt (n : ℝ)) :
    ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) →
      Chebyshev.psi x - x ≤ c * Real.sqrt x
```

with the two ingredients exposed separately:

* `psi_nat_eq_sum : Chebyshev.psi (n : ℝ) = ∑ k ∈ Finset.range (n+1), vonMangoldt k`
* `psi_eq_of_floor : Chebyshev.psi x = Chebyshev.psi ⌊x⌋₊` (`psi` is constant on `[n, n+1)`)
* `psi_sub_le_floor : psi x - x ≤ psi ⌊x⌋₊ - ⌊x⌋₊` (drops `x` to the floor; costs nothing
  because `⌊x⌋₊ ≤ x`)

## What does **not** lift, and why

The lower one-sided statement `x - psi x ≤ c√x` does **not** follow from the natural-number
version, and neither does the two-sided version. At `x = n + 1/2`, `psi x = psi n`, so

```
x - psi x = (n + 1/2) - psi n ≤ c√n + 1/2,     but  c√(n + 1/2) - c√n ≈ c/(4√n) → 0
```

so no constant absorbs the extra `1/2`. This is not a gap in an argument — it is why the
desk's *lower* one-sided interval tasks are stated over `ℕ` rather than `ℝ` (e.g.
`Conjectures.Cuts.Taskb18f7edca4f47990bc5b32db` quantifies `∀ x1 : ℕ`). A real-variable
lower or two-sided statement needs either a natural statement with genuine slack, or a direct
real-variable proof.

## How it is used

Given atoms `[a₁,b₁], …, [aₖ,bₖ]` covering `[a,b]` with matching constants, case-split on
which atom contains `n` and apply `lift_nat_upper` once. That is precisely the shape of the
`[10^11, 10^12]` accepted proof: four atoms (`10^11–3·10^11`, `10^11–5·10^11`,
`5·10^11–7.5·10^11`, `5·10^11–10^12`) plus this lift.
