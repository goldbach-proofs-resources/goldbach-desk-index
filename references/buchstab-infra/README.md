# Two compiled pieces of the missing two-dimensional Buchstab machinery

Both files compiled on `leanprover/lean4:v4.36.0` against whitelisted repository modules.
They are the *reduction* half of the two-dimensional Buchstab project: they turn the deep
sieve at `z = n^{1/3}` into one-dimensional pieces, and they make the `17/18` constant
base explicit. Neither proves the missing asymptotic — that is still open.

## `buchstab_infra.lean` — 272 lines, exit 0, no `sorry`, no added axioms

```
theorem sift_buchstab {n z z₀ : ℕ} (hn : 64 ≤ n) (h : z₀ ≤ z) :
    sift n z = sift n z₀ - ∑ p ∈ (good n z) \ (good n z₀), hitExact n p
    -- hitExact n p = #{u ∈ window n | u.Coprime n ∧ (u*(n-u)).minFac = p}
```

with the two-branch split that reduces the sieve dimension:

```
hitExact n p = hitLeft n p + hitRight n p     -- disjoint, because p ∤ n
hitLeft n p  = hitRight n p                   -- involution u ↦ n - u
hitExact n p = 2 * hitLeft n p                -- exact, not approximate
```

Two facts that are easy to get wrong, both recorded in the source:

- The involution is not free: `window n = Icc ((n+2)/3) (2*n/3)` has `lo + hi = n`
  (`window_endpoints`), for all three residues of `n` mod 3.
- The natural-looking stratification `∑_{z₀<p≤z} #{…, p ∣ u(n-u), minFac > z}` is
  **identically zero** (`p ≤ z` contradicts `minFac > z`), so the correct split is by
  the *least* prime factor, `minFac(u(n-u)) = p`.

After the split, `hitLeft` lives on `u = p·v` and the two conditions become
`minFac(v) > p` and `minFac(n − p·v) > p`: a 2-dimensional sieve becomes two
1-dimensional ones, with `v` only running to `hi/p ≍ n/(3p)`.

## `buch_g1.lean` — 116 lines, exit 0, no `sorry`

Makes the task's `17/18` constant base an explicit theorem, using what is already on
`main` (`FareyCubeSqrtDensityRatio` carries `tail n = ∏_{p ∈ good n}(1−2/p)` with
`log_tail_error` at explicit constant 8, and `FareyInitialSieveLower` carries the
definitions):

```
vol_eq_mainTerm      : vol n z = mainTerm n z
sqrt_mul_ratio       : mainTerm n √n = tail n · mainTerm n (cut n 3)
tail_explicit_upper  : tail n ≤ (4/9)·exp(2(log(3/2) − mass(good n)) + (8/low n)·mass(good n))
sqrt_term_budget     : mainTerm n √n / 8 ≤ (1/18)·E n·mainTerm n (cut n 3),   E n → 1
```

hence `mainTerm n (cut n 3) − mainTerm n √n/8 ≥ mainTerm n (cut n 3)·(17/18 − (E n − 1)/18)`.
This closes the constant bookkeeping only; it does **not** give the lower bound on
`sift`, which is the open part.

## What is still missing

1. The one-dimensional sub-sieve counts with explicit error (the `hitLeft` side).
2. An explicit product `∏_{p≤z}(1−2/p) = 4C₂e^{−2γ}/log²z·(1 ± c/log z)` for arbitrary
   `z ∈ [n^{1/3}, n]`, needed because the Buchstab recursion crosses intermediate levels.
3. The assembly turning 1 and 2 into `sift n (n^{1/3}) ≥ (17/18)·mainTerm`.

Note on inventory: the Mertens material needed for (2) already exists on `main`
(`GoldbachMertensSource.prod_one_minus_div_prime_eq`, an exact identity, and
`E₂p.abs_le` with an explicit constant around 8.6), so (2) is a product estimate
rather than a from-scratch Mertens development.

## Why the *absolute* product constant is not needed (and where the one unavoidable number is)

It is tempting to build `∏_{p≤z}(1−2/p) = 4C₂e^{−2γ}/log²z·(1+O(1/log z))` as the density
input for the Buchstab recursion. That is unnecessary, and it is also the only place in the
whole chain where an explicit numeric constant would be unavoidable:

- Every quantity that actually appears is a **ratio at fixed `z`**: the constant base
  (`mainTerm n √n / mainTerm n (cut n 3) = tail n → 4/9`, in `buch_g1.lean`) and each
  recursion step (`∏_{z₀<p≤z}(1−2/p) = (log z₀/log z)²·(1+O(1/log z₀))`). In a ratio,
  `e^{−γ}` and `C₂` cancel exactly, so neither has to be evaluated.
- The absolute form needs Mertens' constant identity, where the approximation
  `log(1−t) ≈ −t` contributes `Σ_p 2/p² ≈ 0.90` — not a small quantity, so it has to be
  absorbed exactly rather than pushed into an error term. That is why the absolute chain
  would have needed the 3,000-line `MertensSmallRangeCert` (whose olean is not built) or a
  fresh 250–400-line Euler product for `ζ(2)`.

Consequence: the recursion is fed by the **ratio** form only, which is 270–500 lines
cheaper and avoids the single numeric dependency. The absolute form would only be needed
for the reflected-limit task (`x1 = ∏'` over all `n`, a `tprod`), which is separately
unreachable (it entails a pointwise Goldbach asymptotic — see `TRIAGE.md`).

## Three findings that change the shape of the work

**1. The shallow sieve start is free, and `z₀ = 1` is a red herring.**
`cut n U = ⌊n^{1/U}⌋`, so `cut n 4096 = 1` for every `n < 2^4096` — the "start at `z₀ = n^{1/4096}`" picture is
misleading. But the assembly does not need a specific `z₀`: `initial_sieve` already states
`∃U₀ ≥ 8, ∀U ≥ U₀, ∃N₀ ∀n ≥ N₀, P1(cut n U)`, so taking `U := U₀` gives `P1(cut n U₀)` unchanged.
Therefore **P1 needs no work at all**, provided the Buchstab sum is stated for an arbitrary `z₀` with
`1 ≤ z₀ ≤ cut n 3` rather than specialised to `z₀ = 1`. That removes a 100–250-line divisibility-counting
detour.

**2. `Nat` truncated subtraction will silently break the Buchstab identity.**
Writing `sift n z = sift n z₀ − Σ …` and deriving `Σ ≤ sift n z₀` is *invalid* in `Nat`: `omega` produces the
legitimate model `Σ > sift n z₀ ∧ sift n z = 0`. The correct primary form is additive,

```lean
theorem sift_add_buchstab : sift n z + ∑ p ∈ (good n z) \ (good n z₀), hitExact n p = sift n z₀
```

with the subtraction, `z₀ = 1`, and `2·hitLeft` forms derived from it by `omega`. The assembly then never
needs `Nat.cast_sub`, and `(∑ … : ℕ) : ℝ` should be cast as a block rather than pushed through.

**3. The absolute product constant is unnecessary (see above); the ratio only is used.**
`buch_g2a.lean` (exit 0) gives the exact split `∏(1−2/p) = (∏(1−1/p))²·∏(1−1/(p−1)²)`, and `buch_g2c.lean`
(exit 0) sandwiches the product between `exp(−2Σ1/p ∓ 8Σ1/p²)` via
`|Σ_p (log(1−2/p) + 2/p)| ≤ 8·Σ_p 1/p²`. Those are what the recursion multiplies, and both are multiplicative in
form, so repeated multiplication across ~10 recursion levels does not accumulate additive error.

## The frozen task, reduced to one hypothesis — machine-checked

`farey_assemble.lean` (76 lines, exit 0) and `farey_task.lean` (73 lines, exit 0) together give

```
task_of_uniform_budget (hP2 : HP2) : ⟨the frozen statement of L-goldbach-cut-98900f8e866cb9f65eed91d5, verbatim⟩
```

with no hypotheses other than `HP2`:

```lean
def HP2 : Prop :=
  ∀ (n : ℕ), 64 ≤ n → ∀ z₀ : ℕ, 1 ≤ z₀ → z₀ ≤ FareyBrun.cut n 3 →
    ((∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
      2 * FareyBrun.hitLeft n p : ℕ) : ℝ)
      ≤ FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3)
```

`farey_assemble` supplies the shallow start from the **already proved** `FareyBrun.initial_sieve`
(taking `U := U₀` gives `P1(cut n U₀)` unchanged, so no divisibility counting is needed), and
`buchstab_infra` supplies the decomposition. The statement in `farey_task` is the verbatim desk stub —
the six `have` binders (`x1 … x6`), the `∏ … with ¬ …` and `{ … | … }` notations included — and it is
*definitionally equal* to the `FareyBrun.*` form, so a single `exact` closes the proof. (Lesson worth
keeping: `simpa only [...]` on both sides breaks that defeq; `simp` normalisation is one-way.)

**What `HP2` is.** Not a sieving estimate with slack, but the κ = 2, `s = 3` lower-bound sieve:
by the additive Buchstab identity, `Σ_p 2·hitLeft(p) = sift n z₀ − sift n z`, so `HP2` at `z₀ = 1`
says `sift n (cut n 3) ≳ mainTerm n (cut n 3)`. Elementary lower-bound sieves give constant **0**
there (`s = 3 < β₂ ≈ 4.27`), and the "upper-bound direction has no parity obstruction" intuition is
false for the *sum*, because the sum is a difference. That is why this family is frozen, and
`PROJECT.md` records the plan for the one route that could still work (two-dimensional Buchstab
asymptotics at `u = 3`).

## Project conclusion (2026-12-03): the family stays frozen, and here is why, in numbers

`PROJECT-CONCLUSION.md` (Chinese, ready to publish) is the write-up; the one-paragraph English
version:

> The seven tasks of the `farey-inverse-sieve` deep-sieve family (~13,000 points, including
> `L-goldbach-farey-first-hit-middle-lower` at 2,772) ask for `FareyBrun.initial_sieve` at
> `U = 3` where `main` proves it only for `U ≥ 4096`. **The statement is true** — exact counting
> of the Lean definitions gives `sift/mainTerm → 1.01624 ± 5·10⁻⁵` (n up to 10¹⁰), 7.60% above the
> required `17/18`, cross-checked in dimension 1 to four digits — **but it is out of reach in three
> mutually independent, quantified ways**:
>
> 1. `s = log D/log z = 3` with `κ = 2` is below the sifting limit `β₂ = 4.266450`
>    (Diamond–Halberstam; `4.8339866` for the β-sieve), so `f₂(3) = 0` exactly: every
>    Bonferroni / Brun / Selberg-Λ² / β-sieve / Buchstab-iterated lower bound outputs **zero**
>    on the whole interval.
> 2. Pushing the error term down is *equivalent* to the full Buchstab recursion: the truncation
>    error satisfies `|E₃| ≤ X·T(y,p)` with `T(y,p) ≍ log p` for **every** choice of `y`, hence
>    `|E₃|/M ≳ 0.547·log²p ≥ 1`.
> 3. The per-layer deficit of fundamental-lemma-quality estimates integrates to `10.4%·M(z)`
>    against a budget of `1.624%·M(z)` — 6.4× over, and the ratio does not improve with `n`.
>
> What is missing is the κ = 2 Ankeny–Onishi function `σ₂(u)` asymptotics on `u ∈ (2,4]`, which the
> general theory only provides for `u > 2κ = 4`. That is why this is not "research-grade so we skip
> it": the required precision lands inside the empty interval of lower-bound sieves, and the escape
> route needs a theorem that has not been formalised (or, for this range, established) since Brun.

`p2_core.lean` (309 lines, exit 0) is the machine-checked counterpart: `layerMain_telescope` shows
`Σ_p layerMain = M(z₀) − M(z)` exactly, `hP2_iff_sift_lower` shows `HP2` is equivalent to a *lower
bound on the sifted count*, and `hP2_of_layer_bounds` turns per-layer bounds into `HP2`.
`FINAL-INVENTORY.md` lists every artifact with line counts, declaration counts, olean sizes and
compile times, marking the two files that were never compiled.
