import Mathlib
import Conjectures.Goldbach.FareyInitialSieveLower
import Scratch.buchstab_infra

open Finset

/-!
# P2 core：Buchstab 求和的望远镜主项、聚合上界的充分条件、以及缺口的精确形态

本文件把 P2（Buchstab 求和上界）**在代数层面机检闭合**，并把它的真实数学内容钉死。
记号（全部来自 `FareyBrun`）：

* `window n = Icc ((n+2)/3) (2n/3)`，`scale n = |window n| · φ(n)/n`，
* `good n z` = `z` 以内的、不整除 `n` 的素数，
* `mainTerm n z = scale n · ∏_{q ∈ good n z} (1 − 2/q)`，`sift n z` = 深度 `z` 的幸存计数，
* `hitLeft n p` = 最小素因子恰为 `p` 且 `p ∣ u` 的那一支。

## 1. 望远镜主项（精确恒等式，无分析内容）

逐层主项定义为

  `layerMain n z p = scale n · ∏_{q < p, q ∈ good n z} (1 − 2/q) · (2/p)`，

则对任意 `z₀ ≤ z`

  `∑_{p ∈ good n z \ good n z₀} layerMain n z p = mainTerm n z₀ − mainTerm n z`，

**精确**成立（`layerMain_telescope`）。注意主项的系数是 `scale n`，不是 `mainTerm n z`：
两者差因子 `∏_{q ≤ z}(1 − 2/q) = mainTerm n z / scale n`。

## 2. P2 的等价形态（机检）

由加法形式的 Buchstab 恒等式（`sift_add_buchstab`），`∑ 2·hitLeft = sift n z₀ − sift n z`，
于是 P2（`∑ ≤ mainTerm n z₀ − mainTerm n z`）逐字等价于

  `sift n z₀ − mainTerm n z₀ ≤ sift n z − mainTerm n z`，

即「深筛相对自身主项的**超额**不低于浅筛的超额」。取 `z₀ = 1`（此时 `sift n 1 = scale n` 的量级、
超额为 `o(1)`）即得 `sift n z ≥ mainTerm n z − o(1)`：**P2 是一个下界筛命题**。

## 3. 聚合上界的充分条件（机检）

若逐层有上界 `2·hitLeft n p ≤ layerMain n z p + δ p`，则 P2 成立当且仅当 `∑ δ p ≤ 0`。
特别地：任何「统一相对误差」形态 `layerMain · (1 + η)`（`η > 0` 与 `p` 无关）给出的总亏损是
`η · (mainTerm n z₀ − mainTerm n z) > 0`，**永远满足不了 `∑ δ ≤ 0`**（`uniform_eta_not_enough`）。
-/

namespace FareyP2

/-- 第 `p` 层的望远镜主项：`scale n · ∏_{q < p, q ∈ good n z} (1 − 2/q) · (2/p)`。 -/
noncomputable def layerMain (n z p : ℕ) : ℝ :=
  FareyBrun.scale n * ((∏ q ∈ (FareyBrun.good n z).filter (fun q => q < p), (1 - 2/(q:ℝ)))
    * (2/(p:ℝ)))

/-- `sift` 对筛级反单调：`z₀ ≤ z ⇒ sift n z ≤ sift n z₀`。 -/
theorem sift_anti {n z z₀ : ℕ} (h : z₀ ≤ z) : FareyBrun.sift n z ≤ FareyBrun.sift n z₀ := by
  unfold FareyBrun.sift
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, hu.2.1, lt_of_le_of_lt h hu.2.2⟩

/-! ### 1. 望远镜恒等式 -/

/-- **望远镜（一般形式）**：对任意有限集 `S` 与任意 `f`，
`∑_{p ∈ S} (∏_{q ∈ S, q < p} f q) · (1 − f p) = 1 − ∏_{q ∈ S} f q`。
证明用「插入最大元」归纳：设 `a` 是 `S` 的最大元，
则 `p ∈ S` 时 `{q ∈ S : q < p}` 与 `p = a` 时 `{q ∈ S : q < a} = S \ {a}` 都保持形状不变。 -/
theorem telescope_sum : ∀ (S : Finset ℕ) (f : ℕ → ℝ),
    ∑ p ∈ S, (∏ q ∈ S.filter (fun q => q < p), f q) * (1 - f p) = 1 - ∏ q ∈ S, f q := by
  intro S
  refine Finset.induction_on_max S ?_ ?_
  · intro f
    simp
  · intro a s hlt ih f
    have ha : a ∉ s := by
      intro hmem
      exact absurd (hlt a hmem) (lt_irrefl a)
    have hfa : (insert a s).filter (fun q => q < a) = s := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hq | hq, hqa⟩
        · exfalso
          omega
        · exact hq
      · intro hq
        exact ⟨Or.inr hq, hlt q hq⟩
    have hfil : ∀ p ∈ s, (insert a s).filter (fun q => q < p) = s.filter (fun q => q < p) := by
      intro p hp
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hq | hq, hqp⟩
        · exfalso
          have hpa : p < a := hlt p hp
          omega
        · exact ⟨hq, hqp⟩
      · rintro ⟨hq, hqp⟩
        exact ⟨Or.inr hq, hqp⟩
    have hstep :
        ∑ p ∈ insert a s, (∏ q ∈ (insert a s).filter (fun q => q < p), f q) * (1 - f p)
          = (∏ q ∈ s, f q) * (1 - f a)
            + ∑ p ∈ s, (∏ q ∈ s.filter (fun q => q < p), f q) * (1 - f p) := by
      rw [Finset.sum_insert ha, hfa]
      congr 1
      exact Finset.sum_congr rfl (fun p hp => by rw [hfil p hp])
    rw [hstep, ih f, Finset.prod_insert ha]
    ring

/-- **望远镜（差集形式）**：若 `S₀ ⊆ S` 且 `S \ S₀` 的每个元素都大于 `S₀` 的每个元素，
则把 `∏_{q ∈ S, q < p}` 拆成 `(∏_{q ∈ S₀} f q) · ∏_{q ∈ S \ S₀, q < p}` 之后可整体提出。 -/
theorem telescope_sum_sdiff {S S₀ : Finset ℕ} (hsub : S₀ ⊆ S)
    (hlt : ∀ p ∈ S \ S₀, ∀ q ∈ S₀, q < p) (f : ℕ → ℝ) :
    ∑ p ∈ S \ S₀, (∏ q ∈ S.filter (fun q => q < p), f q) * (1 - f p)
      = (∏ q ∈ S₀, f q) - ∏ q ∈ S, f q := by
  classical
  have hsplit : ∀ p ∈ S \ S₀,
      S.filter (fun q => q < p) = S₀ ∪ (S \ S₀).filter (fun q => q < p) := by
    intro p hp
    ext q
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hqS, hqp⟩
      by_cases hq : q ∈ S₀
      · exact Or.inl hq
      · exact Or.inr ⟨⟨hqS, hq⟩, hqp⟩
    · rintro (h | ⟨⟨hqS, _⟩, hqp⟩)
      · exact ⟨hsub h, hlt p hp q h⟩
      · exact ⟨hqS, hqp⟩
  have hdisj : ∀ p ∈ S \ S₀, Disjoint S₀ ((S \ S₀).filter (fun q => q < p)) := by
    intro p hp
    rw [Finset.disjoint_left]
    intro q hq hq'
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq').1).2 hq
  have hfac : ∀ p ∈ S \ S₀, (∏ q ∈ S.filter (fun q => q < p), f q)
      = (∏ q ∈ S₀, f q) * (∏ q ∈ (S \ S₀).filter (fun q => q < p), f q) := by
    intro p hp
    rw [hsplit p hp, Finset.prod_union (hdisj p hp)]
  have hcongr :
      ∑ p ∈ S \ S₀, (∏ q ∈ S.filter (fun q => q < p), f q) * (1 - f p)
        = (∏ q ∈ S₀, f q)
          * ∑ p ∈ S \ S₀, (∏ q ∈ (S \ S₀).filter (fun q => q < p), f q) * (1 - f p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p hp => by rw [hfac p hp]; ring)
  rw [hcongr, telescope_sum (S \ S₀) f]
  have hprod : (∏ q ∈ S, f q) = (∏ q ∈ S \ S₀, f q) * (∏ q ∈ S₀, f q) :=
    (Finset.prod_sdiff hsub).symm
  rw [hprod]
  ring

/-- **望远镜主项**：`∑_{p ∈ good n z \ good n z₀} layerMain n z p = mainTerm n z₀ − mainTerm n z`，
对任意 `z₀ ≤ z` **精确**成立。 -/
theorem layerMain_telescope {n z z₀ : ℕ} (hz : z₀ ≤ z) :
    ∑ p ∈ (FareyBrun.good n z) \ (FareyBrun.good n z₀), layerMain n z p
      = FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n z := by
  classical
  have hsub : FareyBrun.good n z₀ ⊆ FareyBrun.good n z := FareyBrun.good_mono n hz
  have hlt : ∀ p ∈ (FareyBrun.good n z) \ (FareyBrun.good n z₀),
      ∀ q ∈ FareyBrun.good n z₀, q < p := by
    intro p hp q hq
    have hpS : p ∈ FareyBrun.good n z := (Finset.mem_sdiff.mp hp).1
    have hpP : p.Prime := FareyBrun.prime_of_mem_good hpS
    have hpn : ¬ p ∣ n := FareyBrun.not_dvd_of_mem_good hpS
    have hqz : q ≤ z₀ := FareyBrun.le_of_mem_good hq
    by_contra hcon
    have hle : p ≤ q := by omega
    have hmem : p ∈ FareyBrun.good n z₀ := by
      rw [FareyBrun.mem_good_iff]
      exact ⟨hpP.two_le, le_trans hle hqz, hpP, hpn⟩
    exact (Finset.mem_sdiff.mp hp).2 hmem
  have hkey := telescope_sum_sdiff hsub hlt (fun q => (1 : ℝ) - 2/(q:ℝ))
  have h2 : ∀ p : ℕ, (1 : ℝ) - (1 - 2/(p:ℝ)) = 2/(p:ℝ) := fun p => by ring
  simp only [h2] at hkey
  have hmain : FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n z
      = FareyBrun.scale n * (∏ q ∈ FareyBrun.good n z₀, (1 - 2/(q:ℝ)))
        - FareyBrun.scale n * (∏ q ∈ FareyBrun.good n z, (1 - 2/(q:ℝ))) := rfl
  rw [hmain, ← mul_sub, ← hkey, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ => by simp only [layerMain])

/-! ### 2. P2 的等价形态 -/

/-- `∑ 2·hitLeft` 恰好是两级筛计数之差（`ℕ` 恒等式，不用截断减法作假设）。 -/
theorem sum_two_hitLeft_eq {n z₀ : ℕ} (hn : 64 ≤ n) (hz : z₀ ≤ FareyBrun.cut n 3) :
    ∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        2 * FareyBrun.hitLeft n p
      = FareyBrun.sift n z₀ - FareyBrun.sift n (FareyBrun.cut n 3) := by
  have h := FareyBrun.sift_add_buchstab hn hz
  have h2 : ∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        FareyBrun.hitExact n p
      = ∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
          2 * FareyBrun.hitLeft n p :=
    Finset.sum_congr rfl (fun p hp => FareyBrun.hitExact_eq_two_mul_left hn (Finset.mem_sdiff.mp hp).1)
  rw [h2] at h
  omega

/-- **P2 的「超额」形态**：P2 等价于「深筛相对主项的超额 ≥ 浅筛相对主项的超额」。
    `z₀ = 1` 时右边是 `sift n 1 − scale n`（`o(1)` 级），于是 P2 就是 `sift n (cut n 3) ≥ mainTerm`。 -/
theorem hP2_iff_sift_surplus {n z₀ : ℕ} (hn : 64 ≤ n) (hz : z₀ ≤ FareyBrun.cut n 3) :
    (((∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        2 * FareyBrun.hitLeft n p : ℕ) : ℝ)
        ≤ FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3))
      ↔ ((FareyBrun.sift n z₀ : ℝ) - FareyBrun.mainTerm n z₀
        ≤ (FareyBrun.sift n (FareyBrun.cut n 3) : ℝ) - FareyBrun.mainTerm n (FareyBrun.cut n 3)) := by
  have hS := sum_two_hitLeft_eq (n := n) (z₀ := z₀) hn hz
  have hle : FareyBrun.sift n (FareyBrun.cut n 3) ≤ FareyBrun.sift n z₀ :=
    sift_anti (n := n) (z := FareyBrun.cut n 3) (z₀ := z₀) hz
  have hcast : ((∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        2 * FareyBrun.hitLeft n p : ℕ) : ℝ)
      = (FareyBrun.sift n z₀ : ℝ) - (FareyBrun.sift n (FareyBrun.cut n 3) : ℝ) := by
    rw [hS, Nat.cast_sub hle]
  rw [hcast]
  constructor <;> intro h <;> linarith

/-- P2 的「下界」形态：等价于 `sift n (cut n 3) ≥ sift n z₀ − (mainTerm n z₀ − mainTerm n (cut n 3))`。 -/
theorem hP2_iff_sift_lower {n z₀ : ℕ} (hn : 64 ≤ n) (hz : z₀ ≤ FareyBrun.cut n 3) :
    (((∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        2 * FareyBrun.hitLeft n p : ℕ) : ℝ)
        ≤ FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3))
      ↔ ((FareyBrun.sift n z₀ : ℝ)
          - (FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3))
        ≤ (FareyBrun.sift n (FareyBrun.cut n 3) : ℝ)) := by
  have hS := sum_two_hitLeft_eq (n := n) (z₀ := z₀) hn hz
  have hle : FareyBrun.sift n (FareyBrun.cut n 3) ≤ FareyBrun.sift n z₀ :=
    sift_anti (n := n) (z := FareyBrun.cut n 3) (z₀ := z₀) hz
  have hcast : ((∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        2 * FareyBrun.hitLeft n p : ℕ) : ℝ)
      = (FareyBrun.sift n z₀ : ℝ) - (FareyBrun.sift n (FareyBrun.cut n 3) : ℝ) := by
    rw [hS, Nat.cast_sub hle]
  rw [hcast]
  constructor <;> intro h <;> linarith

/-- **压舱石：均匀 `hP2` ⟹ 深筛的下界要求。**
    取 `z₀ = 1`，`hP2_iff_sift_lower` 的两个等价形态立刻给出
    `sift n 1 − (mainTerm n 1 − mainTerm n (cut n 3)) ≤ sift n (cut n 3)`。
    由于 `sift n 1 = |mask n| = scale n + O(τ(n))` 且 `mainTerm n 1 = scale n`，这读作
    `sift n (cut n 3) ≥ mainTerm n (cut n 3) − o(1)`：**hP2 就是对 `κ = 2`、`s = 3` 深筛的下界筛要求**，
    这正是 parity 墙的位置。 -/
theorem hP2_uniform_implies_sift_one
    (hP2 : ∀ (n : ℕ), 64 ≤ n → ∀ z₀ : ℕ, 1 ≤ z₀ → z₀ ≤ FareyBrun.cut n 3 →
      ((∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        2 * FareyBrun.hitLeft n p : ℕ) : ℝ)
        ≤ FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3)) :
    ∀ (n : ℕ), 64 ≤ n →
      (FareyBrun.sift n 1 : ℝ)
          - (FareyBrun.mainTerm n 1 - FareyBrun.mainTerm n (FareyBrun.cut n 3))
        ≤ (FareyBrun.sift n (FareyBrun.cut n 3) : ℝ) := by
  intro n hn
  have h1 : 1 ≤ FareyBrun.cut n 3 := FareyBrun.one_le_cut_three (by omega)
  exact (hP2_iff_sift_lower (n := n) (z₀ := 1) hn h1).mp (hP2 n hn 1 le_rfl h1)

/-! ### 3. 聚合上界的充分条件 -/

/-- **P2 的充分条件（机检）**：逐层上界 `2·hitLeft n p ≤ layerMain n z p + δ p`
配合总亏损条件 `∑ δ p ≤ 0`，即给出 P2 的逐字形态（`farey_assemble.lean` 的 `hP2` 形参）。
换句话说：P2 的全部数学内容就是「逐层上界相对望远镜主项的总亏损不为正」。 -/
theorem hP2_of_layer_bounds
    (hitem : ∀ (n : ℕ), 64 ≤ n → ∀ z₀ : ℕ, z₀ ≤ FareyBrun.cut n 3 →
      ∃ δ : ℕ → ℝ,
        (∀ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
          (2 * (FareyBrun.hitLeft n p : ℝ)) ≤ layerMain n (FareyBrun.cut n 3) p + δ p)
        ∧ (∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀), δ p) ≤ 0) :
    ∀ (n : ℕ), 64 ≤ n → ∀ z₀ : ℕ, 1 ≤ z₀ → z₀ ≤ FareyBrun.cut n 3 →
      ((∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        2 * FareyBrun.hitLeft n p : ℕ) : ℝ)
        ≤ FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3) := by
  intro n hn z₀ _ hz
  obtain ⟨δ, hδ1, hδ2⟩ := hitem n hn z₀ hz
  have hcast : ((∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        2 * FareyBrun.hitLeft n p : ℕ) : ℝ)
      = ∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
          (2 * (FareyBrun.hitLeft n p : ℝ)) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun p _ => by push_cast; ring)
  rw [hcast]
  calc ∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        (2 * (FareyBrun.hitLeft n p : ℝ))
      ≤ ∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
          (layerMain n (FareyBrun.cut n 3) p + δ p) := Finset.sum_le_sum hδ1
    _ = (∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
          layerMain n (FareyBrun.cut n 3) p)
        + ∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀), δ p :=
        Finset.sum_add_distrib
    _ = (FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3))
        + ∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀), δ p := by
        rw [layerMain_telescope hz]
    _ ≤ (FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3)) + 0 := by linarith
    _ = FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3) := by ring

/-- 统一相对误差形态的总亏损：`∑ (η · layerMain) = η · (mainTerm n z₀ − mainTerm n z)`。 -/
theorem uniform_eta_excess {n z₀ : ℕ} (hz : z₀ ≤ FareyBrun.cut n 3) (η : ℝ) :
    ∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        η * layerMain n (FareyBrun.cut n 3) p
      = η * (FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3)) := by
  rw [← Finset.mul_sum, layerMain_telescope hz]

/-- **统一相对误差路线的不可能性**：只要 `η > 0` 且 `mainTerm n (cut n 3) < mainTerm n z₀`，
统一形态 `layerMain · (1 + η)` 的总亏损恒为正，因而永远给不出 `hP2_of_layer_bounds` 的 `∑ δ ≤ 0`。 -/
theorem uniform_eta_not_enough {n z₀ : ℕ} (hz : z₀ ≤ FareyBrun.cut n 3) {η : ℝ} (hη : 0 < η)
    (hM : FareyBrun.mainTerm n (FareyBrun.cut n 3) < FareyBrun.mainTerm n z₀) :
    ¬ (∑ p ∈ (FareyBrun.good n (FareyBrun.cut n 3)) \ (FareyBrun.good n z₀),
        η * layerMain n (FareyBrun.cut n 3) p ≤ 0) := by
  have h := uniform_eta_excess (n := n) (z₀ := z₀) hz η
  have hpos : 0 < η * (FareyBrun.mainTerm n z₀ - FareyBrun.mainTerm n (FareyBrun.cut n 3)) :=
    mul_pos hη (by linarith)
  rw [h]
  linarith

end FareyP2
