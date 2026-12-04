import Scratch.walk_split13_m0
import Scratch.walk_split13_m1
import Scratch.walk_split13_m2
import Scratch.walk_split13_m3
import Scratch.walk_split13_m4

namespace PsiB13
open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid
open scoped Classical

/-- cell 13 assembled from the chain of part modules (`catP` over the part literals) -/
noncomputable def pc13s : ℕ := (catP (catP (catP (unfO 4 495729 (partO bp13_0.val 495729)) (unfO 4 495516 (partO bp13_1.val 495516)) 31726608) (catP (unfO 4 496681 (partO bp13_2.val 496681)) (unfO 2 983303 (partO bp13_3.val 983303)) 31787536) 63439632) (catP (catP (unfO 2 998549 (partO bp13_4.val 998549)) (unfO 2 997370 (partO bp13_5.val 997370)) 31953568) (catP (unfO 2 118569 (partO bp13_6.val 118569)) (unfO 2 7208210 (partO bp13_7.val 7208210)) 3794192) 63869408) 126692864)
noncomputable def pck13s := natK (foldLit 2 13281850 pc13s)
noncomputable def pcv13s : ℕ := unfO 2 13281850 (partO pck13s.val 13281850)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem pck13s_pos : 1 ≤ pck13s.val := by
  decide +kernel

end PsiB13
