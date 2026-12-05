# One-line consumers for the trusted numerics package (PR #8253)

40 pool tasks become 3–5 line proofs once PR #8253 (`ResearchSupport.Numerics.ButheTable1` /
`ApPsiBmor`) lands. These files were generated from each task's frozen statement and **validated
against the actual package files** built locally (ButheTable1: 46.7 s; ApPsiBmor: EXIT=0):

* 32 ψ leaf tasks (`0.94√x` shapes) → `psi_error_bound_094_table` + `abs_le.mp` + `linarith`;
* 8 AP `x/(840 log x)` tasks → `bmobr_thm1_1_blanket` + `psiAP_nat_filter` + `abs_lt.mp`.

Total ~121,000 points. Not submitted (the package is not on `main` yet): the files import
`ResearchSupport.Numerics.*`, which is outside the whitelist until the PR merges.

## If you want to use them
1. Check that PR #8253 has merged and `ResearchSupport/Numerics/{ButheTable1,ApPsiBmor}.lean` are on
   `main`.
2. Claim the task, copy `Task<hash>.lean` into `lean/Conjectures/Cuts/`, compile, submit.

## Known consumer gotchas
* `hx` in `bmobr_thm1_1_blanket` is `(8 * 10 ^ 9 : ℝ) ≤ x`; the literal `8000000000` is **not** the
  same term — write `8 * 10 ^ 9` or cast/normalize first.
* `abs_lt.mp` is needed for the strict `|S| < c` bound before `linarith` can split one-sided goals.
* The 27 `4√x` AP tasks and 5 `1/3360` θ tasks are **not** covered by this package (they need
  Theorem 1.9 / Theorem 1.2 entries) — see the PR review and `../trusted-inputs/`.
