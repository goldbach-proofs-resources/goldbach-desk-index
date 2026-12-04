import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum.Prime
import Scratch.walk_split13_m3

namespace PsiB13
open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid
open scoped Classical

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp13_6 := natK (bankPart (jn (leafW 562) (jn (leafW 563) (jn (leafW 564) (jn (leafW 565) (jn (leafW 566) (jn (leafW 567) (jn (leafW 568) (leafW 569)))))))) 357238229 237137 (partC bp13_5.val 997370) 2 118569 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp13_7 := natK (bankPart (leafW 570) 357475366 14416420 (partC bp13_6.val 118569) 2 7208210 true false true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp13_6_pos : 1 ≤ bp13_6.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp13_7_pos : 1 ≤ bp13_7.val := by
  decide +kernel

end PsiB13
