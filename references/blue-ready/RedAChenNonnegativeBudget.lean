import Mathlib

/-- Blue lemma, proved locally (2026-12-06): the frozen statement of
`L-goldbach-red-a-chen-nonnegative-budget` (89 pts, currently unclaimable because the
28 named tasks are not yet synced into `research/gaps.json`). -/
theorem Conjectures.Goldbach.RedAChenNonnegativeBudget :
    ∀ θ θsw M : ℝ, 0 < θ → 0 < θsw → 2/θ ≤ M → (2/θsw)*(M/2-1) < M/2 → 2*θ+θsw > 2 := by
  intro θ θsw M hθ hθsw h1 h2
  have hM : 0 < M := by
    have : 0 < 2/θ := by positivity
    linarith
  rcases le_or_gt M 2 with hMle | hMgt
  · have hθ1 : 1 ≤ θ := by
      rw [div_le_iff₀ hθ] at h1
      nlinarith
    nlinarith
  · have hM2 : 0 < M/2 := by linarith
    have h2' : (2*(M/2-1))/(M/2) < θsw := by
      rw [div_lt_iff₀ hM2]
      have := mul_lt_mul_of_pos_left h2 hθsw
      field_simp at this ⊢
      linarith
    have hsimp : (2*(M/2-1))/(M/2) = 2 - 4/M := by
      field_simp
      ring
    have hθsw' : 2 - 4/M < θsw := by rw [← hsimp]; exact h2'
    have hθ' : 2/M ≤ θ := by
      have h1' : 2 ≤ M*θ := (div_le_iff₀ hθ).mp h1
      rw [div_le_iff₀ hM]
      linarith
    have h4 : 4/M ≤ 2*θ := by
      rw [div_le_iff₀ hM]
      have h2'' : 2 ≤ M*θ := (div_le_iff₀ hθ).mp h1
      nlinarith
    linarith
