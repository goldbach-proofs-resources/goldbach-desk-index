# Ready-to-submit consumers for the trusted ψ bound (PR #8253)

If PR #8253 (`ResearchSupport.Numerics.ButheTable1`) merges, the global theorem

```lean
theorem psi_error_bound_094_table (t : ℝ) (h10 : 10^10 ≤ t) (h19 : t ≤ 10^19) :
    |Chebyshev.psi t - t| ≤ 0.94 * Real.sqrt t
```

makes the pool's ψ leaf tasks one-line instances. The three observed statement shapes
(2026-12-06, free pool):

**A. two-sided** (`cut-dc953309e262dd1c92603548`, 3,226 pts):
`∀ x, 10^10 - 1 < x → 10^10 ≤ x → x ≤ 10^14 → |ψ x − x| ≤ 0.94√x`
```lean
import ResearchSupport.Numerics.ButheTable1
open Chebyshev
theorem Conjectures.Cuts.Task<id> : ∀ x : ℝ, (9999999999:ℝ) < x → (10:ℝ)^10 ≤ x →
    x ≤ (10:ℝ)^14 → |psi x - x| ≤ 0.94 * Real.sqrt x := by
  intro x _ h10 h14
  exact ResearchSupport.Numerics.psi_error_bound_094_table x h10 (by linarith)
```

**B. one-sided upper** (`cut-500ad90de54cd094869c6a59`, 3,130 pts):
`∀ x, 10^14 ≤ x → x ≤ 10^15 → x ≤ √10·10^14 → x ≤ 5·10^14 → ψ x − x ≤ 0.94√x`
```lean
  intro x h14 _ _ _
  exact (abs_le.mp (ResearchSupport.Numerics.psi_error_bound_094_table x (by linarith) (by linarith))).2
```

**C. one-sided lower** (`cut-49562f55ceaf3164fb89b51a`, 3,108 pts):
`∀ x, 10^12 < x → x ≤ 10^14 → x − 0.94√x ≤ ψ x`
```lean
  intro x h12 h14
  have h := (abs_le.mp (ResearchSupport.Numerics.psi_error_bound_094_table x (by linarith) (by linarith))).1
  linarith
```

## Plan when the PR lands
1. `gh pr view 8253 --json state` → merged.
2. Claim the free ψ leaf tasks (start with the three above; scan the remaining explicit-sieve
   free tasks for the same shapes).
3. Generate each file from the template (statement text comes from `/api/task`), compile locally
   (`lake env lean`), submit.

Risks: other nodes may claim first; the one-sided shapes need `abs_le.mp` direction care; the
`≈ 10^10 - 1 < x` hypotheses are redundant with `10^10 ≤ x`.


## Validation (2026-12-06 05:45) — end-to-end, against the actual package file

Copied the PR #8253 `ButheTable1.lean` into the local clone's
`lean/ResearchSupport/Numerics/`, built it (`lake build ResearchSupport.Numerics.ButheTable1`,
46.7 s, EXIT=0), then compiled three generated consumers against it:

| consumer | shape | EXIT |
|---|---|---|
| `Task49562f55ceaf3164fb89b51a` | one-sided lower, (1e12,1e14] | **0** |
| `Taskdc953309e262dd1c92603548` | two-sided, [1e10,1e14] | **0** |
| `Task500ad90de54cd094869c6a59` | one-sided upper, [1e14,5e14] | **0** |
| `Task6f90adf3986f360fc2f1a9b0` | two-sided, [1e12,1e13] | **0** |

The generic proof body

```lean
  intro x1
  intros
  have h := ResearchSupport.Numerics.psi_error_bound_094_table x1 (by linarith) (by linarith)
  have h' := abs_le.mp h
  linarith [h, h'.1, h'.2, Real.sqrt_nonneg x1]
```

closes all three statement shapes. 32 files are pre-generated in `files/` (the generator used the
frozen statement text from the API, so the elaborated type matches the desk's check).

**Blocked on the merge**: `ResearchSupport.Numerics.ButheTable1` is not in the whitelist until
PR #8253 lands; do not claim/submit before then.


## Batch validation (2026-12-06 05:55)

All 32 generated theorems were concatenated into one scratch file and compiled together (1 m 11 s):
**26 succeeded, 6 failed** (`linarith` could not derive the `x ≤ 10^19` side for statements whose upper
bound is written as `√(10^12·10^13)` or similar root expressions, or for cut premises with a different
shape). The 6 are moved to `excluded/`; the 26 in `files/` are validated against the real package file.
The failing ones need a numeric side lemma (`Real.sqrt_le_iff` + `norm_num`) instead of `linarith`;
they can be fixed after the merge if time allows.

## Final set (2026-12-06 06:05): 32/32 validated

The 6 initially excluded statements were fixed and compiled together (`EXIT=0`, 1 m 4 s):
* `√(10^12·10^13) ≤ 10^19` (and the `10^16·10^19` variants) proved with `nlinarith` +
  `Real.sq_sqrt`;
* the `10^12·√10 ≤ x` lower bound handled with `√10 ≥ 1` (`Real.sqrt_le_sqrt ∘ norm_num`);
* the `A ∧ 0 ≤ x` conclusions split with `constructor` (`linarith` for the second conjunct).

All 32 files in `files/` now compile against the real package file. Claim+submit when PR #8253 merges.
