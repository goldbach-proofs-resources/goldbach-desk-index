/-
  R6 aux: telescoping + normalizer-related sums.
-/
import IntervalSieveUncond

open scoped BigOperators
open Finset

namespace SievePortM1

noncomputable section

lemma harmonic_eq_sum_Ioc (z : ℕ) :
    (harmonic z : ℝ) = ∑ d ∈ Finset.Ioc 0 z, (1 : ℝ) / (d : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rw [show Finset.Icc 1 z = Finset.Ioc 0 z by
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]
  exact Finset.sum_congr rfl fun d _ => (one_div _).symm

/-! ## Block 1: telescoping -/

lemma telescope_inv (N : ℕ) (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Ioc 2 N, ((1:ℝ)/((n:ℝ)-1) - 1/(n:ℝ))) = 1/2 - 1/(N:ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [Finset.Ioc_self]
  | succ M hM ih =>
    have hset : Finset.Ioc 2 (M + 1) = insert (M + 1) (Finset.Ioc 2 M) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : (M + 1) ∉ Finset.Ioc 2 M := by simp [Finset.mem_Ioc]
    rw [hset, Finset.sum_insert hnot, ih]
    have hM2 : (2:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
    have hM0 : (0:ℝ) < (M:ℝ) := by linarith
    push_cast
    have hM1 : ((M:ℝ) + 1 - 1) = (M:ℝ) := by ring
    rw [hM1]
    field_simp
    ring

end

end SievePortM1
