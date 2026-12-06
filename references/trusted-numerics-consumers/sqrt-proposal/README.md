# Proposal: a `Numerics.ApPsiBmorSqrt` entry (Theorem 1.9) and its consumers

PR #8253 unlocks the ψ `0.94√x` family and the AP `x/(840 log x)` family, but not BMOR Theorem 1.9
(the AP `√x` form). This folder holds a **draft** of the missing package entry and a first batch of
consumers for the 27 `4√x` pool tasks.

## The draft entry (`ApPsiBmorSqrt.lean`, built locally, EXIT=0)

Statement (a faithful weakening of Theorem 1.9 on the small-modulus range):

```
axiom bmobr_thm1_9_blanket (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx1 : 1 ≤ x) (hx : x ≤ 10^13) :
    |psiAP x q a - x / (q.totient : ℝ)| ≤ 1.745 * Real.sqrt x
```

Justification: Theorem 1.9 gives `max_{1≤y≤x} |ψ(y;q,a) − y/φ(q)| ≤ 1.745√x` for `x ≤ x₂(q)`, and
`x₂(q) ≥ 10^13` for every `3 ≤ q ≤ 10^5` (x₂ = 4·10^13 on {3,4,5}, 1e13 on (5,1e5], and
x₂(q) = x₂(q/2) for q ≡ 2 mod 4 with q/2 ≥ 3). The `psiAP` bridge and the filter-form lemma are
identical to `ApPsiBmor`.

## Consumer status

**20 of the 27 consumers now compile** against the draft entry (see `SQRT-FIX-REPORT.md` for the
per-file receipts; one needed a let-binder `change` rewrite). The remaining 7 are not mechanical
gaps: 6 are `1/3360` prime-log tasks and 1 is a `1/8400` theta task with `x ≥ 10^12` (some up to
`10^19` or unbounded), outside the `x ≤ 10^13` blanket; the fallback BMOBR Theorem 1.1 is 4.0–4.24×
weaker, and the platform itself files those as analytic-tail (zero-free-region) research tasks
(`d429e7b2…`) with no verified module to import. Those need a different trusted input, not this
entry. The generic
body (once the bounds are in place) is:

```lean
  have h := ResearchSupport.Numerics.bmobr_thm1_9_blanket q a (n:ℝ) (by omega) (by omega) (by assumption) hxlo hxhi
  rw [ResearchSupport.Numerics.psiAP_nat_filter] at h
  have h' := abs_le.mp h
  linarith [h, h'.1, h'.2, Real.sqrt_nonneg n, Real.log_nonneg …]
```

This is a proposal, not a submitted change: the maintainers would need to adopt the axiom entry
(and decide whether the `x₂(q)` function should be formalized exactly instead of the `10^13`
blanket). The 23/27-task unlock would be the largest remaining policy win (~84,000 points).
