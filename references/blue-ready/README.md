# Ready blue lemma: `red-a-chen-nonnegative-budget` (89 pts)

Proved locally on 2026-12-06 (`EXIT=0`), as an artifact for the moment the desk syncs the
28 named tasks into `research/gaps.json` (see discussion #8258 for the blockage).

Task: prove `∀ θ θsw M : ℝ, 0 < θ → 0 < θsw → 2/θ ≤ M → (2/θsw)*(M/2−1) < M/2 → 2θ+θsw > 2`.

Proof idea: split on `M ≤ 2`. For `M ≤ 2`, `2/θ ≤ M` gives `θ ≥ 1`, so `2θ > 2`. For `M > 2`,
`(2/θsw)(M/2−1) < M/2` gives `θsw > 2 − 4/M`, and `2/θ ≤ M` gives `2θ ≥ 4/M`; adding,
`2θ + θsw > 2`. All divisions cleared with `div_le_iff₀` / `div_lt_iff₀`.

When the registry syncs: claim, write the file with the module name
`Conjectures.Goldbach.RedAChenNonnegativeBudget` (the frozen statement uses the
`by classical exact` wrapper; the elaborated type is the plain `∀ ...` above), compile, submit.
