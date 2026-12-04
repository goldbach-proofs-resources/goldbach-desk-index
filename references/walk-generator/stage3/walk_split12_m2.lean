import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum.Prime
import Scratch.walk_split12_m1

namespace PsiB12
open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid
open scoped Classical

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp12_12 := natK (bankPart (jn (leafW 220) (jn (leafW 221) (jn (leafW 222) (jn (leafW 223) (jn (leafW 224) (jn (leafW 225) (jn (leafW 226) (jn (leafW 227) (jn (leafW 228) (jn (leafW 229) (jn (leafW 230) (jn (leafW 231) (jn (leafW 232) (jn (leafW 233) (jn (leafW 234) (jn (leafW 235) (jn (leafW 236) (jn (leafW 237) (jn (leafW 238) (jn (leafW 239) (jn (leafW 240) (jn (leafW 241) (jn (leafW 242) (jn (leafW 243) (jn (leafW 244) (jn (leafW 245) (leafW 246))))))))))))))))))))))))))) 341503309 1942144 (partC bp12_11.val 484497) 4 485536 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp12_13 := natK (bankPart (jn (leafW 247) (jn (leafW 248) (jn (leafW 249) (jn (leafW 250) (jn (leafW 251) (jn (leafW 252) (jn (leafW 253) (jn (leafW 254) (jn (leafW 255) (jn (leafW 256) (jn (leafW 257) (jn (leafW 258) (jn (leafW 259) (jn (leafW 260) (jn (leafW 261) (jn (leafW 262) (jn (leafW 263) (jn (leafW 264) (jn (leafW 265) (jn (leafW 266) (jn (leafW 267) (jn (leafW 268) (jn (leafW 269) (jn (leafW 270) (jn (leafW 271) (jn (leafW 272) (jn (leafW 273) (jn (leafW 274) (jn (leafW 275) (leafW 276)))))))))))))))))))))))))))))) 343445453 1882634 (partC bp12_12.val 485536) 4 470659 true false (Nat.ble (Nat.succ 345328087) (tg (Nat.succ 871366656))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp12_12_pos : 1 ≤ bp12_12.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp12_13_pos : 1 ≤ bp12_13.val := by
  decide +kernel

end PsiB12
