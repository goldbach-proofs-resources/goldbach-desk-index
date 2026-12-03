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
