import Mathlib

open Finset

namespace FareyU3Probe

noncomputable section

def window (n : ℕ) := Icc ((n+2)/3) ((2*n)/3)
def primes (z : ℕ) := (Icc 2 z).filter Nat.Prime
def good (n z : ℕ) := (primes z).filter (fun p => ¬ p ∣ n)
def scale (n : ℕ) : ℝ := ((window n).card:ℝ) * n.totient / n
def mainTerm (n z : ℕ) : ℝ := scale n * ∏ p ∈ good n z, (1 - 2/(p:ℝ))
def sift (n z : ℕ) := ((window n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card
def cut (n U : ℕ) := ⌊(n:ℝ)^((1:ℝ)/U)⌋₊

theorem cut_three_eq (n : ℕ) : cut n 3 = ⌊(n:ℝ)^(1/3:ℝ)⌋₊ := by
  unfold cut
  norm_num

/-- the middle window really is the literal Finset.Icc form -/
example (n : ℕ) : window n = Icc ((n + 2) / 3) ((2 : ℕ) * n / 3) := rfl

/-- the prime set really is the literal filter form -/
example (z : ℕ) : primes z = Finset.filter Nat.Prime (Icc (2 : ℕ) z) := rfl

/-- mainTerm equals the literal product form -/
theorem mainTerm_lit (n z : ℕ) :
    (↑(Icc ((n + 2) / 3) ((2 : ℕ) * n / 3)).card : ℝ) * (↑n.totient : ℝ) / (↑n : ℝ)
        * ∏ x5 ∈ Finset.filter Nat.Prime (Icc (2 : ℕ) z) with ¬x5 ∣ n, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ))
      = mainTerm n z := by
  simp only [mainTerm, scale, good, primes, window]

/-- sift equals the literal filter-card form -/
theorem sift_lit (n z : ℕ) :
    ({x6 ∈ Icc ((n + 2) / 3) ((2 : ℕ) * n / 3) | x6.Coprime n ∧ z < (x6 * (n - x6)).minFac}.card)
      = sift n z := by
  simp only [sift, window]

end
end FareyU3Probe
