import Mathlib
import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Goldbach.RoughFifthPairSwitch

/-!
# M0-linked — agreement of the standalone skeleton with the verified modules

This file is the machine check that the self-contained definitions in
`Conjectures.Goldbach.RoughFifthPairSwitch` coincide, definitionally, with the ones
used by the verified developments:

* box geometry and the two convolution helpers: `Conjectures.Cuts.Taske724d7d203de1af512de02c5`
  (declarations `z`, `root`, `TSw_delta`, `TSw_L`, `TSw_J`, `TSw_U`, `TSw_M`,
  `primeInd`, `convSeq`, around lines 13559 to 13582 of that module);
* the sieving primorial and local density: `Conjectures.Goldbach.RoughFifthMass`
  (`sievingPrimes`, `primorial`, `progressionDensity`, around lines 44260 and 44520).

It needs the two large modules to be compiled first, so it is expected to be built
only in a long window. Every statement below is an equality of the two definitions;
each is expected to hold by `rfl` (definitional equality after unfolding), and in a
few cases a `simp only` with the definition list may be needed instead.
-/

open Finset
open scoped BigOperators

namespace Conjectures.Goldbach.PairSwitch

open Taske724d7d203de1af512de02c5_chen_triple_switch_aux

/-! ### Box geometry -/

theorem boxZ_eq_verified (x : ℕ) :
    boxZ x = Taske724d7d203de1af512de02c5_z x := rfl

theorem boxRoot_eq_verified (x : ℕ) :
    boxRoot x = Taske724d7d203de1af512de02c5_root x := rfl

theorem boxDelta_eq_verified (x : ℕ) : boxDelta x = TSw_delta x := rfl

theorem boxL_eq_verified (x j : ℕ) : boxL x j = TSw_L x j := rfl

theorem boxJ_eq_verified (x : ℕ) : boxJ x = TSw_J x := rfl

theorem boxU_eq_verified (x j : ℕ) : boxU x j = TSw_U x j := rfl

theorem boxM_eq_verified (x j : ℕ) : boxM x j = TSw_M x j := rfl

/-! ### Convolution helpers -/

theorem primeInd_eq_verified (L U : ℕ) :
    primeInd L U = Taske724d7d203de1af512de02c5_primeInd L U := rfl

theorem convSeq_eq_verified (α β : ℕ → ℝ) (M N : ℕ) :
    convSeq α β M N = Taske724d7d203de1af512de02c5_convSeq α β M N := rfl

/-! ### Primorial and local density -/

theorem sievingPrimes_eq_verified (N : ℕ) :
    sievingPrimes N = GoldbachRoughFifth.sievingPrimes N := rfl

theorem primorial_eq_verified (N : ℕ) : primorial N = GoldbachRoughFifth.primorial N := rfl

theorem progressionDensity_eq_verified :
    progressionDensity = GoldbachRoughFifth.progressionDensity := rfl

/-! ### Fields of the reflected sieve, compared with the verified central sieve -/

theorem reflectedSieve_prodPrimes (N X : ℕ) (he : Even N) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (reflectedSieve N X he w hw).prodPrimes = (GoldbachRoughFifth.centralSieve N he).prodPrimes :=
  rfl

theorem reflectedSieve_nu (N X : ℕ) (he : Even N) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (reflectedSieve N X he w hw).nu = (GoldbachRoughFifth.centralSieve N he).nu := rfl

end Conjectures.Goldbach.PairSwitch
