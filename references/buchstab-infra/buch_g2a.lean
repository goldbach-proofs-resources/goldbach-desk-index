import Mathlib

/-!
# G2 (part 1) — `∏(1−2/p)` 到 1D 乘积 × C₂ 因子的精确分解（乘性、显式常数）

`∏_{3≤p∈S}(1−2/p) = (∏(1−1/p))² · ∏(1−1/(p−1)²)`（逐素数恒等式，**无误差**），
且第二因子与其极限之差只受 `Σ_{p∈S} 1/(p−1)²` 控制（显式常数）。
两者都是乘性常数，在 Buchstab 递推里被反复乘除时不会产生加性误差累积。
-/

open Finset

namespace BuchG2

/-- 逐素数恒等式：`1−2/p = (1−1/p)²(1−1/(p−1)²)`（`p > 2`）。 -/
theorem two_div_eq (p : ℕ) (hp : 2 < p) :
    (1 - 2 / (p : ℝ)) = (1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h1 : (p : ℝ) ≠ 0 := by linarith
  have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- 乘积形式（`S` 只含 `p > 2`）。 -/
theorem prod_two_eq (S : Finset ℕ) (h2 : ∀ p ∈ S, 2 < p) :
    (∏ p ∈ S, (1 - 2 / (p : ℝ)))
      = (∏ p ∈ S, (1 - 1 / (p : ℝ))) ^ 2 * ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  rw [Finset.prod_congr rfl (fun p hp => two_div_eq p (h2 p hp)), Finset.prod_mul_distrib,
    Finset.prod_pow]

/-- 基本估计（连同上界 `∏(1−u) ≤ 1`）：`0 ≤ u ≤ 1`。 -/
theorem one_sub_prod_le_sum_mul (S : Finset ℕ) (u : ℕ → ℝ)
    (h0 : ∀ p ∈ S, 0 ≤ u p) (h1 : ∀ p ∈ S, u p ≤ 1) :
    (1 - ∏ p ∈ S, (1 - u p) ≤ ∑ p ∈ S, u p) ∧ (∏ p ∈ S, (1 - u p) ≤ 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hA, hB⟩ := ih (fun p hp => h0 p (mem_insert_of_mem hp))
      (fun p hp => h1 p (mem_insert_of_mem hp))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ u a := h0 a (mem_insert_self a s)
    have ha1 : u a ≤ 1 := h1 a (mem_insert_self a s)
    have hP0 : 0 ≤ ∏ p ∈ s, (1 - u p) :=
      prod_nonneg (fun p hp => by
        have h1p : u p ≤ 1 := h1 p (mem_insert_of_mem hp)
        linarith)
    constructor
    · nlinarith [hA, ha0, hB, hP0, mul_le_mul_of_nonneg_left hB ha0]
    · nlinarith [ha1, hB, hP0]

/-- 推论：`1 − ∏(1−u) ≤ Σu`。 -/
theorem one_sub_prod_le_sum (S : Finset ℕ) (u : ℕ → ℝ)
    (h0 : ∀ p ∈ S, 0 ≤ u p) (h1 : ∀ p ∈ S, u p ≤ 1) :
    1 - ∏ p ∈ S, (1 - u p) ≤ ∑ p ∈ S, u p :=
  (one_sub_prod_le_sum_mul S u h0 h1).1

/-- C₂ 因子（`p ≥ 3`）的有限逼近下界：`∏(1−1/(p−1)²) ≥ 1 − Σ 1/(p−1)²`。 -/
theorem one_sub_sum_le_prod_c2 (S : Finset ℕ) (h3 : ∀ p ∈ S, 3 ≤ p) :
    1 - ∑ p ∈ S, (1 / ((p : ℝ) - 1) ^ 2) ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have h := one_sub_prod_le_sum S (fun p => 1 / ((p : ℝ) - 1) ^ 2)
    (fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3 p hp
      have : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
      positivity)
    (fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3 p hp
      have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
      rw [div_le_one hpos]
      nlinarith)
  linarith

/-- **主定理 · 下界（乘性、显式）**：`∏(1−2/p) ≥ (∏(1−1/p))²·(1 − Σ 1/(p−1)²)`。 -/
theorem prod_two_lower (S : Finset ℕ) (h3 : ∀ p ∈ S, 3 ≤ p) :
    (∏ p ∈ S, (1 - 1 / (p : ℝ))) ^ 2 * (1 - ∑ p ∈ S, (1 / ((p : ℝ) - 1) ^ 2))
      ≤ ∏ p ∈ S, (1 - 2 / (p : ℝ)) := by
  have h2 : ∀ p ∈ S, 2 < p := fun p hp => lt_of_lt_of_le (by norm_num) (h3 p hp)
  rw [prod_two_eq S h2]
  exact mul_le_mul_of_nonneg_left (one_sub_sum_le_prod_c2 S h3) (sq_nonneg _)

/-- **主定理 · 上界（乘性、显式）**：`∏(1−2/p) ≤ (∏(1−1/p))²`。 -/
theorem prod_two_upper (S : Finset ℕ) (h3 : ∀ p ∈ S, 3 ≤ p) :
    (∏ p ∈ S, (1 - 2 / (p : ℝ))) ≤ (∏ p ∈ S, (1 - 1 / (p : ℝ))) ^ 2 := by
  have h2 : ∀ p ∈ S, 2 < p := fun p hp => lt_of_lt_of_le (by norm_num) (h3 p hp)
  rw [prod_two_eq S h2]
  have hle : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ 1 :=
    (one_sub_prod_le_sum_mul S (fun p => 1 / ((p : ℝ) - 1) ^ 2)
      (fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3 p hp
        have : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
        positivity)
      (fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3 p hp
        have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
        rw [div_le_one hpos]; nlinarith)).2
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ))) ^ 2 * ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)
      ≤ (∏ p ∈ S, (1 - 1 / (p : ℝ))) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    _ = (∏ p ∈ S, (1 - 1 / (p : ℝ))) ^ 2 := mul_one _

/-- 区间拆分：整段的 C₂ 因子 = 前缀 × 后缀（乘性，便于逐段累积常数）。 -/
theorem prod_c2_split (A B : Finset ℕ) (hdisj : Disjoint A B) :
    (∏ p ∈ A ∪ B, (1 - 1 / ((p : ℝ) - 1) ^ 2))
      = (∏ p ∈ A, (1 - 1 / ((p : ℝ) - 1) ^ 2))
        * ∏ p ∈ B, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
  prod_union hdisj

end BuchG2
