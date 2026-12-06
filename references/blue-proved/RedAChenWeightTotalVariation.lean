import Mathlib

/-- Total-variation bound for the Chen lower-bound weight: if `C ⊆ S` and every weight is at most
`1` on `C` and at most `0` outside `C`, then the `ℓ¹` norm on `S` is at most
`2 * |C| - ∑ W`. -/
theorem Conjectures.Goldbach.RedAChenWeightTotalVariation :
    ∀ S C : Finset ℕ, C ⊆ S → ∀ W : ℕ → ℝ,
      (∀ p ∈ S, W p ≤ if p ∈ C then (1:ℝ) else 0) →
      ∑ p ∈ S, |W p| ≤ 2*(C.card:ℝ) - ∑ p ∈ S, W p := by
  intro S C hCS W hW
  have key : ∑ p ∈ S, (|W p| + W p) ≤ 2 * (C.card : ℝ) := by
    calc ∑ p ∈ S, (|W p| + W p)
        ≤ ∑ p ∈ S, 2 * (if p ∈ C then (1:ℝ) else 0) := by
          refine Finset.sum_le_sum ?_
          intro p hp
          have h := hW p hp
          by_cases hpc : p ∈ C
          · rw [if_pos hpc] at h ⊢
            rcases le_or_gt 0 (W p) with h0 | h0
            · rw [abs_of_nonneg h0]; linarith
            · rw [abs_of_neg h0]; linarith
          · rw [if_neg hpc] at h ⊢
            have h' : W p ≤ 0 := h
            rcases le_or_gt 0 (W p) with h0 | h0
            · have hz : W p = 0 := le_antisymm h' h0
              simp [hz]
            · rw [abs_of_neg h0]; linarith
      _ = 2 * ∑ p ∈ S, (if p ∈ C then (1:ℝ) else 0) := by rw [Finset.mul_sum]
      _ = 2 * (C.card : ℝ) := by
          have hf : S.filter (fun p => p ∈ C) = C := by
            ext x
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hCS h, h⟩⟩
          rw [Finset.sum_boole, hf]
  have hsplit : ∑ p ∈ S, (|W p| + W p) = ∑ p ∈ S, |W p| + ∑ p ∈ S, W p :=
    Finset.sum_add_distrib
  linarith
