/-
Trusted numerical input for the arithmetic-progression psi family, sqrt form.

Primary source: M. A. Bennett, G. Martin, K. O'Bryant, A. Rechnitzer,
"Explicit bounds for primes in arithmetic progressions",
Illinois J. Math. 62 (2018) 427-532, Theorem 1.9 (psi part), arXiv:1802.00085v3.

Theorem 1.9 states, for 1 <= q <= 10^5, gcd(a,q) = 1, x <= x_2(q),

  max_{1 <= y <= x} |psi(y; q, a) - y / phi(q)| <= 1.745 * sqrt(x).

Since x_2(q) >= 10^13 for every 3 <= q <= 10^5 (x_2(q) = 4*10^13 for q in {3,4,5},
1e13 for 5 < q <= 1e5, and x_2(q) = x_2(q/2) for q = 2 mod 4 with q/2 >= 3), the pointwise
statement on the small-modulus range used by the pool is the faithful weakening recorded below.

The axiom is the single trusted input of this file; the bridge lemmas identifying `psiAP` with the
pool's filtered natural-number sums are the same as in ApPsiBmor.
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

open scoped BigOperators

namespace ResearchSupport.Numerics

/-- `psi(x; q, a) = sum_{n <= x, n = a (mod q)} Lambda(n)`, the paper's
`psi(x; q, a)` (BMOBR, eq. (1.5)), as a function of the real variable `x`. -/
noncomputable def psiAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0

/-- Bennett-Martin-O'Bryant-Rechnitzer, Theorem 1.9 (psi part), on the small-modulus range:
for `3 <= q <= 105`, `gcd(a, q) = 1`, `1 <= x <= 10^13`,
`|psi(x; q, a) - x / phi(q)| <= 1.745 * sqrt(x)`. This is the pointwise form of the paper's
`max_{1 <= y <= x}` statement, using `x_2(q) >= 10^13` on this range. -/
axiom bmobr_thm1_9_blanket (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx1 : (1 : ℝ) ≤ x) (hx : x ≤ (10 : ℝ) ^ (13 : ℕ)) :
    |psiAP x q a - x / (q.totient : ℝ)| ≤ 1.745 * Real.sqrt x

/-- The real-variable `psiAP` at a natural argument is exactly the pool's filtered sum. -/
theorem psiAP_nat (q a n : ℕ) :
    psiAP (n : ℝ) q a =
      ∑ x ∈ Finset.range (n + 1),
        if x % q = a % q then ArithmeticFunction.vonMangoldt x else 0 := by
  unfold psiAP
  rw [Nat.floor_natCast]

/-- Filter form, matching the pool's task statements verbatim. -/
theorem psiAP_nat_filter (q a n : ℕ) :
    psiAP (n : ℝ) q a =
      ∑ x ∈ (Finset.range (n + 1)).filter (fun x => x % q = a % q),
        ArithmeticFunction.vonMangoldt x := by
  rw [psiAP_nat, Finset.sum_filter]

end ResearchSupport.Numerics
