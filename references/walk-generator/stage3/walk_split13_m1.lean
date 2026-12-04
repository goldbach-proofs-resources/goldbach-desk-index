import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum.Prime
import Scratch.walk_split13_m0

namespace PsiB13
open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid
open scoped Classical

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp13_2 := natK (bankPart (jn (leafW 350) (jn (leafW 351) (jn (leafW 352) (jn (leafW 353) (jn (leafW 354) (jn (leafW 355) (jn (leafW 356) (jn (leafW 357) (jn (leafW 358) (jn (leafW 359) (jn (leafW 360) (jn (leafW 361) (jn (leafW 362) (jn (leafW 363) (jn (leafW 364) (jn (leafW 365) (jn (leafW 366) (jn (leafW 367) (jn (leafW 368) (jn (leafW 369) (jn (leafW 370) (jn (leafW 371) (jn (leafW 372) (jn (leafW 373) (jn (leafW 374) (jn (leafW 375) (jn (leafW 376) (jn (leafW 377) (jn (leafW 378) (jn (leafW 379) (jn (leafW 380) (jn (leafW 381) (jn (leafW 382) (jn (leafW 383) (jn (leafW 384) (jn (leafW 385) (jn (leafW 386) (jn (leafW 387) (jn (leafW 388) (jn (leafW 389) (jn (leafW 390) (jn (leafW 391) (jn (leafW 392) (leafW 393)))))))))))))))))))))))))))))))))))))))))))) 349293064 1986721 (partC bp13_1.val 495516) 4 496681 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp13_3 := natK (bankPart (jn (leafW 394) (jn (leafW 395) (jn (leafW 396) (jn (leafW 397) (jn (leafW 398) (jn (leafW 399) (jn (leafW 400) (jn (leafW 401) (jn (leafW 402) (jn (leafW 403) (jn (leafW 404) (jn (leafW 405) (jn (leafW 406) (jn (leafW 407) (jn (leafW 408) (jn (leafW 409) (jn (leafW 410) (jn (leafW 411) (jn (leafW 412) (jn (leafW 413) (jn (leafW 414) (jn (leafW 415) (jn (leafW 416) (jn (leafW 417) (jn (leafW 418) (jn (leafW 419) (jn (leafW 420) (jn (leafW 421) (jn (leafW 422) (jn (leafW 423) (jn (leafW 424) (jn (leafW 425) (jn (leafW 426) (jn (leafW 427) (jn (leafW 428) (jn (leafW 429) (jn (leafW 430) (jn (leafW 431) (jn (leafW 432) (jn (leafW 433) (jn (leafW 434) (jn (leafW 435) (jn (leafW 436) (jn (leafW 437) (jn (leafW 438) (jn (leafW 439) (jn (leafW 440) (jn (leafW 441) (leafW 442))))))))))))))))))))))))))))))))))))))))))))))))) 351279785 1966606 (partC bp13_2.val 496681) 2 983303 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp13_2_pos : 1 ≤ bp13_2.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp13_3_pos : 1 ≤ bp13_3.val := by
  decide +kernel

end PsiB13
