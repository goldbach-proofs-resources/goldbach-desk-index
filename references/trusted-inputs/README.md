# Trusted numerics inputs: what the primary sources actually say

`VERIFICATION.md` compares the two proposed trusted inputs against the papers:

* `Lib.Numerics.psi_error_bound_094` — Büthe 2018, Theorem 2 (1.5), **verbatim** (`11 < x ≤ 10^19`,
  constant `0.94`);
* `Lib.Numerics.bmobr_thm1_1_blanket` — Bennett–Martin–O'Bryant–Rechnitzer 2018, Theorem 1.1,
  small-modulus corollary (`3 ≤ q ≤ 10^4`, `x ≥ 8·10^9`, constant `1/840`), with both bounds checked
  against the authors' own tables: max `c_ψ = 0.0011278 < 1/840 = 0.0011905`, max
  `x_ψ = 1,333,804,249 < 8·10^9`.

Also recorded: the paper's printed endpoint 1423 in (1.6) should be 1427, matching the desk's frozen
task text. Nothing here judges the authors' computations; it checks the transcriptions, which is the
part the platform can check.
