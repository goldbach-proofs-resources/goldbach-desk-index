import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum.Prime
import Scratch.walk_split13_m2

namespace PsiB13
open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid
open scoped Classical

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp13_5 := natK (bankPart (jn (leafW 499) (jn (leafW 500) (jn (leafW 501) (jn (leafW 502) (jn (leafW 503) (jn (leafW 504) (jn (leafW 505) (jn (leafW 506) (jn (leafW 507) (jn (leafW 508) (jn (leafW 509) (jn (leafW 510) (jn (leafW 511) (jn (leafW 512) (jn (leafW 513) (jn (leafW 514) (jn (leafW 515) (jn (leafW 516) (jn (leafW 517) (jn (leafW 518) (jn (leafW 519) (jn (leafW 520) (jn (leafW 521) (jn (leafW 522) (jn (leafW 523) (jn (leafW 524) (jn (leafW 525) (jn (leafW 526) (jn (leafW 527) (jn (leafW 528) (jn (leafW 529) (jn (leafW 530) (jn (leafW 531) (jn (leafW 532) (jn (leafW 533) (jn (leafW 534) (jn (leafW 535) (jn (leafW 536) (jn (leafW 537) (jn (leafW 538) (jn (leafW 539) (jn (leafW 540) (jn (leafW 541) (jn (leafW 542) (jn (leafW 543) (jn (leafW 544) (jn (leafW 545) (jn (leafW 546) (jn (leafW 547) (jn (leafW 548) (jn (leafW 549) (jn (leafW 550) (jn (leafW 551) (jn (leafW 552) (jn (leafW 553) (jn (leafW 554) (jn (leafW 555) (jn (leafW 556) (jn (leafW 557) (jn (leafW 558) (jn (leafW 559) (jn (leafW 560) (leafW 561))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 355243489 1994740 (partC bp13_4.val 998549) 2 997370 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp13_5_pos : 1 ≤ bp13_5.val := by
  decide +kernel

end PsiB13
