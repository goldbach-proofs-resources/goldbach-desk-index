import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum.Prime
import Scratch.walk_split13_m1

namespace PsiB13
open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid
open scoped Classical

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp13_4 := natK (bankPart (jn (leafW 443) (jn (leafW 444) (jn (leafW 445) (jn (leafW 446) (jn (leafW 447) (jn (leafW 448) (jn (leafW 449) (jn (leafW 450) (jn (leafW 451) (jn (leafW 452) (jn (leafW 453) (jn (leafW 454) (jn (leafW 455) (jn (leafW 456) (jn (leafW 457) (jn (leafW 458) (jn (leafW 459) (jn (leafW 460) (jn (leafW 461) (jn (leafW 462) (jn (leafW 463) (jn (leafW 464) (jn (leafW 465) (jn (leafW 466) (jn (leafW 467) (jn (leafW 468) (jn (leafW 469) (jn (leafW 470) (jn (leafW 471) (jn (leafW 472) (jn (leafW 473) (jn (leafW 474) (jn (leafW 475) (jn (leafW 476) (jn (leafW 477) (jn (leafW 478) (jn (leafW 479) (jn (leafW 480) (jn (leafW 481) (jn (leafW 482) (jn (leafW 483) (jn (leafW 484) (jn (leafW 485) (jn (leafW 486) (jn (leafW 487) (jn (leafW 488) (jn (leafW 489) (jn (leafW 490) (jn (leafW 491) (jn (leafW 492) (jn (leafW 493) (jn (leafW 494) (jn (leafW 495) (jn (leafW 496) (jn (leafW 497) (leafW 498)))))))))))))))))))))))))))))))))))))))))))))))))))))))) 353246391 1997098 (partC bp13_3.val 983303) 2 998549 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp13_4_pos : 1 ≤ bp13_4.val := by
  decide +kernel

end PsiB13
