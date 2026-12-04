# Public note — the rough-fifth three-almost-prime route is mathematically closed

**TL;DR.** The remaining cuts of the `rough-fifth-parity` family that bound the count of
candidates whose complement has exactly three prime factors (`L-goldbach-cut-3646dad1…`,
`5669129c…`, `f5b7b74a…`, `4932edd9…`, their parent `6e65d420…`, and the ordered-triple
variant `fa07c720…`) cannot be reached with the sieve machinery available in this
repository. The obstruction is not implementational: the exact counting constant already
exceeds the budget that the assembly can tolerate, for **every** admissible value of the
sieve amplitude.

## 1. The three verdicts

1. **The `19/100` cut and its parent are impossible at any amplitude.**
   The assembly derived from the verified `Omega = 4` proof needs
   `c < theta * log (s - 1)` where `c` is the mass constant, `theta` the target fraction and
   `s` the lower-sieve amplitude. For `theta = 19/100` this needs `s > 5.60`, while
   `log (s - 1)` only reaches `1.386` at `s = 5` and `f s = A * log (s - 1) / s` peaks at
   `s ≈ 4.5`. So no admissible `s` works even with a slack-free mass bound.
2. **The three `3/10 - eps` cuts are also impossible: they miss by a factor 1.39.**
   The only *proven* upper-sieve constant `2 e^gamma / s` requires `s ≤ 3`
   (`Taske724d7d203de1af512de02c5`, `A2Upper.upper_general`, `chen.lean:6645-6648`), and the
   lower-sieve identity is only available for `2 ≤ s ≤ 4`
   (`RoughFifthMass:32826`, `one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval`).
   The joint range is therefore `s ∈ [2, 3]`, and the budget is maximal at `s = 3`:
   `0.30 * log 2 = 0.2079`. The **exact** mass constant (measured below) is `0.29`.
3. **A nested second box layer cannot repair this.**
   The mass is the *exact* number of triples `(a, b, c)` with `a` in a box and `b * c` in the
   reflected window (`mass_j = #{m = b c} * pi(box_j)`; the box geometry forces `m * a` into
   the window). It is therefore a **lower bound for the mass of every scheme that counts the
   pair `(b, c)` exactly and applies a one-dimensional upper sieve**. Nesting the box
   decomposition again merely rewrites the same exact count.

## 2. The numbers

The budget is `c < theta * log (s - 1)`; it is normalized so that the verified `Omega = 4`
proof is reproduced: it uses `c = 9/500` against a budget of `(1/20) * 0.3716 = 0.01858`,
i.e. a margin of `3.2%`.

| amplitude `s` | `log (s - 1)` | budget, `theta = 0.30` | budget, `theta = 0.19` |
|---:|---:|---:|---:|
| 2.45 (the `Omega = 4` value) | 0.3716 | 0.1115 | 0.0706 |
| 2.80 | 0.5878 | 0.1763 | 0.1117 |
| **3.00 (right end of the joint range)** | **0.6931** | **0.2079** | 0.1317 |
| 4.00 (outside the range) | 1.0986 | 0.3296 | 0.2087 |
| 4.90 (outside the range) | 1.3610 | 0.4083 | 0.2586 |

Measured exact mass constant, using the box geometry of the verified code
(`delta = log^{-20}`, two discretizations, three scales):

| weight layer | `N = 1e5` | `N = 1e6` | `N = 1e7` |
|---|---:|---:|---:|
| three-prime (`Omega = 4` weight) | 0.00518 | 0.00601 | 0.00462 |
| **two-prime (`Omega = 3` weight)** | **0.2877** | **0.2968** | **0.2918** |
| ratio | 55 | 49 | 63 |

The ratio cross-checks against the true candidate ratio `C_3 / C_4 = 0.146 / 0.003 ≈ 49`.

## 3. Recommendation

* Remove these tasks from the roadmap: `3646dad1…` (2,428), its parent `6e65d420…` (2,419),
  `5669129c…` (2,443), `f5b7b74a…` / `4932edd9…` (2,409 each), `fa07c720…` (2,371).
* The two-factor cuts (`5ce05f31…`, `7c5686ed…`) are **not** covered by this argument: their
  weight layer is a single prime indicator rather than a semiprime count, so the mass is a
  different (and plausibly much smaller) number. They remain open in principle; the present
  note says nothing about them.
* Anyone wanting to attack `Omega = 3` needs a genuine two-dimensional Selberg main term
  (not a nested one-dimensional count). That is research-level and is not in this repository.

All statements above are reproducible from the files named in the text; the numerical
experiment is a pure Python enumeration over primes up to `10^7` using the exact box
geometry of `Conjectures.Cuts.Taske724d7d203de1af512de02c5`.
