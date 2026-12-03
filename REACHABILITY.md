# Reachability: what is one proof away from closing a parent

Generated 2026-12-03T03:48:09Z from **all 600** zero-claim tasks of the 2026-12-03T03:32Z pool

The desk resolves a parent once every premise of its cut is proved, so a parent with exactly
one unproved premise is the cheapest structural win on the board: one submission scores that
premise and closes the ancestor. Of the 58 distinct parents touched by the
zero-claim pool, **2 are in that state**.

## `L-goldbach-farey-first-hit-middle-lower` — 2772 points, locked behind one premise

- track `farey-inverse-sieve`, depth 0, cut with 2 premises
- missing premise: **`L-goldbach-cut-98900f8e866cb9f65eed91d5`** — 1912 points, `active_claims = 0`, `takes_cuts = False`
- file `lean/Conjectures/Cuts/Task98900f8e866cb9f65eed91d5.lean`

Frozen statement of the missing premise:

```lean
have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := Nat.sqrt; ∃ (x7 : ℕ), (64 : ℕ) ≤ x7 ∧ ∀ (x8 : ℕ), x7 ≤ x8 → (10 : ℕ) ^ (6 : ℕ) < x8 → Even x8 → x3 x8 (x5 x8) - x3 x8 (x6 x8) / (8 : ℝ) ≤ (↑(x4 x8 (x5 x8)) : ℝ)
```

Plain summary: {"en": "The middle first-hit lower sieve on the tail n greater than 10^6.", "zh": "尾段 n > 10^6 上的中段首次命中下界筛。"}

## `L-goldbach-shifted-prime-pair-sieve-566` — 2409 points, locked behind one premise

- track `minor-truncation`, depth 0, cut with 2 premises
- missing premise: **`L-goldbach-cut-4f2432a65a523b33697972b7`** — 1902 points, `active_claims = 0`, `takes_cuts = False`
- file `lean/Conjectures/Cuts/Task4f2432a65a523b33697972b7.lean`

Frozen statement of the missing premise:

```lean
have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 x6 : ℕ),         x4 ≤ x5 →           (10 : ℕ) ^ (12 : ℕ) < x5 →             (0 : ℕ) < x6 →               x6 < x5 →                 have x11 : Finset ℕ := {x11 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x11 ∧ x11 + x6 ≤ x5 ∧ Nat.Prime (x11 + x6)};                 have x12 : ℝ := ∏ x12 ∈ x6.primeFactors with (2 : ℕ) < x12, ((↑x12 : ℝ) - (1 : ℝ)) / ((↑x12 : ℝ) - (2 : ℝ));                 (↑x11.card : ℝ) ≤ ((283 / 50 : ℝ) + x2) * x1 * (↑x5 : ℝ) * x12 / Real.log (↑x5 : ℝ) ^ (2 : ℕ)
```

Plain summary: {"en": "Uniform sieve bound on the large range: for every ε>0 there is N₀ such that all max(N₀,10^12)<N and 0<h<N satisfy the same bound; this is the asymptotic range carrying the analytic input.", "zh": "大区间上的一致筛上界：对任意 ε>0，存在 N₀，使所有 max(N₀,10^12)<N 与 0<h<N 都满足同一上界。该段对应筛法的渐近主项，是解析输入所在。"}

## Method and caveats

- Parent premise status comes from `cut_inputs` on `/api/task?lemma=<parent>`; `proved` is the desk's flag.
- The 58 parents counted are only those reachable from the zero-claim pool in one hop.
  Parents whose children are all claimed by others are not listed, so this is a lower bound on
  what is one proof away.
- `resolved` on a parent is the desk's flag and may lag the submit that closes it.
- The per-gap endpoint is rate limited (HTTP 429); the crawl caches every response and backs off.
