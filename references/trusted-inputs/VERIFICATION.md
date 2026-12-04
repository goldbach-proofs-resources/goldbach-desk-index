# Primary-source verification of the two trusted numerics inputs (2026-12-04)

The desk's two proposed literature inputs (`Lib.Numerics.psi_error_bound_094` and
`Lib.Numerics.bmobr_thm1_1_blanket`) were checked against the **primary sources**, not against
internal transcriptions. This verifies the *transcription*; the separate policy question — whether
to trust the authors' computations — is untouched.

## 1. Büthe, `An analytic method for bounding ψ(x)` — faithful, verbatim

Source: arXiv:1511.02032v2 (22 Oct 2017), to appear in Math. Comp. 87 (2018) 1991–2009.

Abstract: *"The method has been implemented and used to calculate the bound `|ψ(t) − t| ≤ 0.94√t` for
`11 < t ≤ 10^19`."*

Theorem 2, equation (1.5):

```
|x − ψ(x)| ≤ 0.94 √x        for  11 < x ≤ 10^19
```

The proposed axiom is **exactly this**:

```lean
axiom psi_error_bound_094 : ∀ x : ℝ, 11 < x → x ≤ (10:ℝ)^19 → |Chebyshev.psi x - x| ≤ 0.94 * √x
```

Same constant, same two endpoints, same strictness of the lower endpoint. No widening, no narrowing.

**Caution on the θ conjuncts (1.6)/(1.7).** The paper prints (1.6) as `x − ϑ(x) ≤ 1.95√x` for
`1423 ≤ x ≤ 10^19`, and (1.7) as `x − ϑ(x) > 0.05√x` for `1 ≤ x ≤ 10^19`. The desk's frozen task
text deliberately starts (1.6) at **1427**, with the remark that "the printed limit 1423 of (1.6)
fails just below the prime 1427". Any trusted θ input should therefore use 1427, not 1423; the tasks
already do.

## 2. Bennett–Martin–O'Bryant–Rechnitzer, `Explicit bounds for primes in arithmetic progressions` — faithful, with constants confirmed from the authors' tables

Source: arXiv:1802.00085v3 (27 Nov 2018), Illinois J. Math. 62 (2018) 427–532.

Abstract (flagship shape): for `gcd(a,q)=1`, `3 ≤ q ≤ 10^5`,

```
|θ(x;q,a) − x/φ(q)| < (1/160) x/log x      for all x ≥ 8·10^9,
```

"with sharper constants obtained for individual such moduli q", and the same shapes for `ψ` and `π`.

Theorem 1.1 is the `ψ(x;q,a)` statement with **per-modulus** constants `c_ψ(q)` and thresholds
`x_ψ(q)`:

```
|ψ(x;q,a) − x/φ(q)| < c_ψ(q) · x/log x      for x ≥ x_ψ(q).
```

The proposed axiom `bmobr_thm1_1_blanket` is the small-modulus corollary:

```lean
axiom bmobr_thm1_1_blanket (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq4 : q ≤ 10^4) (ha : a.Coprime q) (hx : (8*10^9:ℝ) ≤ x) :
    |psiAP x q a - x / (q.totient : ℝ)| < x / (840 * Real.log x)
```

i.e. `c_ψ(q) ≤ 1/840` and `x_ψ(q) ≤ 8·10^9` uniformly for `3 ≤ q ≤ 10^4`. Both claims were checked
against the authors' published tables (`c_all_rounded.txt`, `x0-all-xm-xe.txt`, from
nt.math.ubc.ca/BeMaObRe/):

| quantity | claim | measured over `3 ≤ q ≤ 10^4` |
|---|---|---|
| `c_ψ(q)` | `≤ 1/840 = 0.001190476…` | **max 0.0011278 at q = 9240** ✓ |
| `x_ψ(q)` | `≤ 8·10^9` | **max 1,333,804,249 at q = 5** ✓ |

So the blanket is a valid weakening of the paper's per-modulus bounds on this range, and the desk's
tasks (which only need `q ≤ 30` or `q ≤ 105`) are inside it with room to spare.

## 3. What this does and does not establish

* **Established:** both axioms state exactly what the cited theorems state (one verbatim, one as a
  uniform weakening of published per-modulus constants that the tables confirm). A consumer citing
  them is citing the papers faithfully.
* **Not established:** whether the underlying computations are correct. Büthe's bound rests on
  ~1,200 CPU-hours of zero computations up to height `10^11`; BMOBR's constants rest on their own
  computations and interval arithmetic. Trusting the inputs means trusting those published
  computations; no formalization can replay them inside the platform's 45-minute / 6.5 GiB kernel
  budget.
* **One live erratum-shaped detail:** the printed endpoint 1423 in (1.6) should be 1427; the desk's
  frozen text already uses 1427, so a trusted θ input must follow the task text, not the paper's
  printed number.

## 4. Addendum: BKLNW 2021 Table 8 is indeed a ψ-table (structure checked)

The desk also cites "Broadbent–Kadiri–Lumley–Ng–Wilk (2021, Math. Comp. 90, 2281–2315),
Appendix B.1, Table 8, rows b = 40, 45, 50, 100" for `|ψ(x) − x|` bounds on `[e^40,e^45]`, …,
`[e^100,e^200]`. That paper is titled *Sharper bounds for the Chebyshev function θ(x)* (arXiv:2002.11068),
so a θ-bound citation would have been suspect. Reading the paper (ar5iv full text) settles it:

* Theorem 2 in that paper is explicitly about ψ: `|ψ(x) − x|/x ≤ ε(b)` for all `x ≥ e^b`;
* its Appendix B.1, Table 8 is titled *"Table for ψ(x): |ψ(x) − x| < ε(b,b') x for every
  e^b ≤ x ≤ e^b'"* — i.e. the cited table is the ψ table, with the per-interval ε the task needs;
* the paper's own text quotes ψ-side values (`ε(b) = 6.95·10⁻⁹` for `x ≥ e⁴⁶`, `4.60·10⁻¹⁴` for
  `x ≥ e³⁰⁰⁰`), consistent in order of magnitude with the desk's rows.

The exact four table entries (`1.93378e-8`, `1.09073e-8`, `1.11990e-9`, `2.45299e-12`) are inside the
appendix table, which the page fetch truncates; this note therefore confirms the citation's
structure and location, **not** the four printed digits. No mis-citation was found.


## 5. Addendum: Theorem 1.1's own constants (verbatim), not just the tables

The ar5iv full text of arXiv:1802.00085 was read for Theorem 1.1 itself. It states (1.9)–(1.11):

```
|ψ(x;q,a) − x/φ(q)| < c_ψ(q) · x/log x        for all x ≥ x_ψ(q)
c_ψ(q) ≤ c₀(q) = { 1/840,  3 ≤ q ≤ 10^4
                 { 1/160,  q > 10^4
x_ψ(q) ≤ x₀(q) = { 8·10^9,                3 ≤ q ≤ 10^5
                 { exp(0.03 √q log³q),    q > 10^5
```

So the proposed blanket (`3 ≤ q ≤ 10^4`, `x ≥ 8·10^9`, constant `1/840`) is **literally the paper's
own (1.10)/(1.11) specialisation**, not merely a table-consistent weakening. The table check in §2
is then a consistency check on top of a verbatim match.
