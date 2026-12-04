import Scratch.walk_split12_m0
import Scratch.walk_split12_m1
import Scratch.walk_split12_m2

namespace PsiB12
open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid
open scoped Classical

/-- cell 12 assembled from the chain of part modules (`catP` over the part literals) -/
noncomputable def pc12s : ℕ := (catP (catP (catP (unfO 4 439784 (partO bp12_0.val 439784)) (catP (unfO 4 441914 (partO bp12_1.val 441914)) (unfO 4 453881 (partO bp12_2.val 453881)) 28282496) 28146128) (catP (catP (unfO 4 458015 (partO bp12_3.val 458015)) (unfO 4 499371 (partO bp12_4.val 499371)) 29312960) (catP (unfO 4 484497 (partO bp12_5.val 484497)) (unfO 4 468521 (partO bp12_6.val 468521)) 31007760) 61272704) 85476992) (catP (catP (unfO 4 482636 (partO bp12_7.val 482636)) (catP (unfO 4 487259 (partO bp12_8.val 487259)) (unfO 4 484989 (partO bp12_9.val 484989)) 31184528) 30888688) (catP (catP (unfO 4 499371 (partO bp12_10.val 499371)) (unfO 4 484497 (partO bp12_11.val 484497)) 31959744) (catP (unfO 4 485536 (partO bp12_12.val 485536)) (unfO 4 470659 (partO bp12_13.val 470659)) 31074304) 62967504) 93112464) 207742768)
noncomputable def pck12s := natK (foldLit 4 6640925 pc12s)
noncomputable def pcv12s : ℕ := unfO 4 6640925 (partO pck12s.val 6640925)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem pck12s_pos : 1 ≤ pck12s.val := by
  decide +kernel

end PsiB12
