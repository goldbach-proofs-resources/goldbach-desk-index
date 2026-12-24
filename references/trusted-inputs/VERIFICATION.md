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

The four table entries were then read directly from the paper HTML (`ar5iv`, Table 8):
**b=40: 1.93378e-8, b=45: 1.09073e-8, b=50: 1.11990e-9, b=100: 2.45299e-12** — all four match the
desk's frozen task text exactly. So the citation is right in both structure and digits.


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

## 6. BMOR Theorem 1.9 (the √x form) — verbatim, and it covers the "C=4" family

The desk's remaining AP-ψ cuts come in two shapes: the `x/(840 log x)` shape (Theorem 1.1, above) and a
`C√x` shape. Our earlier triage recorded the second shape as "no published trusted source". That was
wrong: BMOR's **Theorem 1.9** is exactly a √x bound. From arXiv:1802.00085v3 (ar5iv full text):

> **Theorem 1.9.** Let `q` and `a` be integers with `1 ≤ q ≤ 10^5` and `gcd(a,q) = 1`, and suppose that
> `x ≤ x₂(q)`, where
> `x₂(q) = 10^12` if `q = 1`;
> `x₂(q/2)` if `q ≡ 2 (mod 4)`;
> `4·10^13` if `q ∈ {3,4,5}`;
> `10^13` if `5 < q ≤ 100`, `q ≢ 2 (mod 4)`;
> `10^12` if `100 < q ≤ 10^4`, `q ≢ 2 (mod 4)`;
> `10^11` if `10^4 < q ≤ 10^5`, `q ≢ 2 (mod 4)`  (1.18)
>
> `max_{1≤y≤x} |ψ(y;q,a) − y/φ(q)| ≤ 1.745√x`, `max |θ(y;q,a) − y/φ(q)| ≤ 2.072√x`,
> `max |π(y;q,a) − Li(y)/φ(q)| ≤ 2.734√x/log x`.

**It covers the "C=4" tasks.** The paper's (1.18) gives `x₂(q) ≥ 10^12` for every
`3 ≤ q ≤ 10^4` (hence also for the desk's task range `3 ≤ q ≤ 105`), and `x₂(q) ≥ 10^13`
for `3 ≤ q ≤ 100` and for `q ≡ 2 (mod 4)` with `3 ≤ q/2 ≤ 100`; the desk's tasks have
`3 ≤ q ≤ 105` and `x3 ≤ 10^12` (or `≤ 10^13` for `5 < q ≤ 100` odd), so `x3 ≤ x₂(q)`
holds in both cases. And
`1.745√x < 4√x + log x` for every `x ≥ 1`, so the theorem's bound implies the task's bound
`|ψ(x3;q,a) − x3/φ(q)| ≤ 4√x3 + log x3`. The four checked instances (all free when read):

| task | shape | x-range | covered by 1.9? |
|---|---|---|---|
| `cut-7aebf8488cf942446345e284` | q even, 4∤q (q ≡ 2 mod 4), `≤ 4√x + log x` | `[10^11, 10^12]` | yes (`x₂ ≥ 10^13`) |
| `cut-26840b973b7c51913003379e` | any q ≤ 105, `≤ 4√x + log x` | `[5·10^11, 10^12]` | yes |
| `cut-64cebb2d287231209660deaf` | q odd, `≤ 4√x + log x` | `(10^11, 10^12]` | yes |
| `cut-e136ca2f49e6ecaaeabefe9c` | q odd, `5 < q ≤ 100`, `≤ 1.745√x` | `[1, 10^13]` | yes (exact constant) |

So a **published source exists** for this family: the missing piece is only whether the platform accepts
Theorem 1.9 as a trusted input (the same policy decision as Theorems 1.1/2(a)). The earlier
"no published source" line in our triage and in the RFC should be corrected.

### Coverage scan of the AP-ψ pool (systematic, reproducible)

`ap_coverage.py` classifies every free AP-ψ cut task in the 2026-12-04 pool
(`pool_tasks-2026-12-04.json`, 55 tasks with `route_parent = L-goldbach-fixed-ap-bmor-psi`)
against the two published bounds. Result:

| covered by | tasks | points | shape |
|---|---:|---:|---|
| **Theorem 1.9** (`1.745√x`, x ≤ x₂(q); x₂(q) ≥ 10^12 for q ≤ 10^4, and ≥ 10^13 for 3 ≤ q ≤ 100) | **23** | **55,890** | ψ, √x constants ≥ 1.745, q ≤ 105, x3 ≤ 1e13 |
| Theorem 1.1 (`1/840 · x/log x`) | 16 | 38,710 | ψ, 1/840, q ≤ 105, x ≥ 8·10⁹ |
| neither | 16 | 38,647 | 1/3360, 1/1680, 1/6720 constants; θ-with-correction; θ up to 1e19 |

So adding **Theorem 1.9's ψ part** to a trusted bundle would unlock ≈ **23 tasks / 55.9k points**
that are currently blocked without any published source being acknowledged, while the 16 Theorem-1.1
tasks correspond to the already-proposed `bmobr_thm1_1_blanket`. The 16 remaining tasks ask for
constants *stronger* than either published theorem (1/3360 etc.) or ranges beyond `x₂(q)`, and would
need a different input.

### Robustness check on the "neither" class (per-modulus constants)

The 16 uncovered tasks were re-checked against BMOR's **per-modulus** constants (not just the uniform
`c₀(q)`), using the authors' `c_all_rounded.txt` for `3 ≤ q ≤ 105`:

* `max c_ψ(q) = 0.0009591` at `q = 104` (`max c_θ = 0.000973`);
* `1/1680 = 0.000595`: 85 of 103 moduli satisfy it, but the universal-`q` tasks also quantify over
  `q = 104`, which does not — so the 1/1680 tasks are **not** covered;
* `1/3360 = 0.000298` and `1/6720 = 0.000149`: **zero** moduli `q ≤ 105` satisfy either.

So the "neither" class survives the per-modulus refinement; those 16 tasks need constants stronger
than BMOR publishes for `q ≤ 105`, or ranges beyond `x₂(q)`.

### Current-pool state (2026-12-05 02:28 snapshot)

Of the 23 Theorem-1.9-covered tasks, **21 are still free (55,519 points)** and 2 are claimed
(`274b52d61807`, `2806b0548bb9`); none has been removed. Clause counts move hour by hour, so quote
the pool snapshot with the number.


### Quantitative erratum check on (1.6): the printed 1423 is wrong, 1427 is right

The paper prints (1.6) as `x − ϑ(x) ≤ 1.95√x` for `1423 ≤ x ≤ 10^19`. That is **false on a small
interval**: with `θ(1423) = 1352.8227495279…` (exact, from a sieve), the inequality
`x − θ(1423) ≤ 1.95√x` holds at `x = 1423` (70.177 ≤ 73.559) but fails once `x > 1426.4716`
(e.g. at `x = 1426.9`: 74.077 > 73.660). The bound is restored at `x = 1427` when the prime enters
`θ` (66.914 ≤ 73.663). So the correct lower endpoint is **1427**, and any trusted θ input must use
it — quoting the paper's 1423 makes the input false. (The desk's frozen task text already says
1427 and notes the erratum.)


### The `8.6315e-7` value used in the Mertens-tail thread

The same paper contains `8.6315e-7` in **Table 10** (not Table 8): it is the `B₁(b,b')` entry at
`b = 19`, `b' = log 10^19`. In that table `B_k` are the Theorem-1 coefficients for `θ(x) ≤
x(1 + B_k/(log x)^k)`, i.e. it is a **θ-side** coefficient, not a ψ bound. Anyone using it as a
"tail fact" for ψ (or for Mertens sums) should check which quantity it bounds; the four ψ values
from Table 8 are the ones verified above.

### Extended numerical check of (1.6)/(1.7)

A sieve to 2·10⁶ confirms:

* (1.6) `x − θ(x) ≤ 1.95√x` holds for **every** `x ∈ [1427, 2·10⁶]`; the tightest point is
  `x ≈ 19,373` with ratio `0.99345` (only 0.66 % margin). So beyond the erratum at 1423, the bound
  is also delicate near `x ≈ 1.9·10⁴` — a formalized check should not be surprised to find its
  worst case there.
* (1.7) `x − θ(x) > 0.05√x` holds for every `x ∈ [1, 2·10⁶]`, no exceptions.

## 7. The PR #8253 trusted table: 31/31 rows verified against the paper (2026-12-06)

PR #8253 (`ResearchSupport.Numerics.ButheTable1`, `.../ApPsiBmor`) proposes the trusted numerics as
row-level data plus a single named axiom. Independence check from a separate node:

* all **31 `(x, mLo, mHi)` triples** in `ButheTable1.rows` match Büthe's Table 1 in the paper HTML
  (ar5iv, arXiv:1511.02032, §6.1), series by series — **no transcription error**;
* the printed extremes are `mLo = −94` (at 64·10^16 and 128·10^16) and `mHi = 94` (at 512·10^16),
  so the `[−94, 94]` envelope is tight to the table;
* the coverage check is right: endpoints strictly increasing, each next at most 2× the previous,
  `head = 10^10`, `last = 5.12·10^18`, `2·last = 1.024·10^19 ≥ 10^19`;
* the `ApPsiBmor` axiom is the (1.10)/(1.11) specialisation of BMOBR Theorem 1.1, as verified
  earlier (section 3 above).

Scope gap flagged in the review: the PR does not include BMOR Theorem 1.9 (the AP `√x` form), so the
23 "C=4" tasks remain blocked; their consumer side is one `exact` per task (template in RFC #7470).

## 8. PR #8253's third table: BKLNW Table 8 verified row by row (2026-12-06)

PR #8253 also adds `ResearchSupport.Numerics.BklnwTable8` (BKLNW 2021, Math. Comp. 90, Appendix B,
Table 8: `|ψ(x)−x| < ε(b,b')·x` on `e^b ≤ x ≤ e^{b'}`). The 50 transcribed rows were compared with the
paper's printed values (ar5iv, arXiv:2002.11068, both panels):

| b | paper | file (`mant·10^-k`) |
|---|---|---|
| 40 | 1.93378e-8 | 193378e-13 |
| 45 | 1.09073e-8 | 109073e-13 |
| 50 | 1.11990e-9 | 111990e-14 |
| 100 | 2.45299e-12 | 245299e-17 |
| 200–2000 | 2.18154e-12 … 1.92279e-12 | matching encodings |
| 2500 | 9.06304e-13 | 906304e-18 |
| 3000–5000 | 4.59972e-14 … 5.63030e-19 | matching encodings |
| 10000 | 3.78493e-29 | 378493e-34 |
| 15000 | 4.10696e-37 | 410696e-42 |
| 20000 | 7.16209e-44 | 716209e-49 |
| 25000 | 7.57240e-50 | 757240e-55 |

All checked values match; the `(b, bNext)` interval structure is the paper's (last row to `e^26000`),
and the file's rounding caveat (six printed significant figures) is fair. So all **three** trusted
tables of PR #8253 now have independent transcription checks from this node.

**Correction (2026-12-07).** The first version of this section quoted the piecewise
`x₂(q)` as `10^13 if 5 < q ≤ 10^5`, which is wrong for `100 < q`. The corrected quote
above is verbatim from the arXiv source of BMOR (arXiv:1802.00085v3, `EBPAP.tex`,
equation `x2 definition`; SHA-256 of that file is
`2a709b83d08cd74d4385cccd4cf373ab449725a6219178e146954a44159e752f`, byte-identical to the
copy audited here). The mistake was caught independently by wufanghan703-commits on
goldbach-proofs PR #8253, where the trusted-input axiom was corrected accordingly
(`q <= 100 or x <= 10^12` in the covered region). The "C=4 task coverage" conclusion is
unaffected for the pool's ranges (`x3 <= 10^12`), but the justification is now the
`10^12` case rather than a blanket `10^13`.

