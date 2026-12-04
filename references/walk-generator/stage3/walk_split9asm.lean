import Scratch.walk_split9a
import Scratch.walk_split9b
import Scratch.walk_smalltier_bankB1a

namespace PsiT9
open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid
open scoped Classical

/-- cell 9 assembled from two modules (`catP` over the part literals) -/
noncomputable def pc9s : ℕ := (catP (catP (catP (unfO 16 199629 (partO t9_0.val 199629)) (unfO 16 244963 (partO t9_1.val 244963)) 51104960) (catP (unfO 16 233983 (partO t9_2.val 233983)) (unfO 16 247872 (partO t9_3.val 247872)) 59899632) 113815440) (catP (catP (unfO 16 244963 (partO t9_4.val 244963)) (unfO 16 233983 (partO t9_5.val 233983)) 62710496) (catP (unfO 16 247872 (partO t9_6.val 247872)) (unfO 16 6968 (partO t9_7.val 6968)) 63455120) 122610128) 237170176)
noncomputable def pck9s := natK (foldLit 16 1660232 pc9s)
noncomputable def pcv9s : ℕ := unfO 16 1660232 (partO pck9s.val 1660232)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem pck9s_pos : 1 ≤ pck9s.val := by
  decide +kernel

end PsiT9

theorem pc9_split_eq : PsiT9.pc9s = Psi12.pc9 := by
  decide +kernel
theorem pck9_split_eq : PsiT9.pck9s.val = Psi12.pck9.val := by
  decide +kernel
