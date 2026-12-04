import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum.Prime
import Scratch.walk_split9a

namespace PsiT9
open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid
open scoped Classical

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def t9_4 := natK (bankPart (jn (blockL 0 19) (jn (blockL 0 20) (jn (blockL 0 21) (jn (blockL 0 22) (blockL 0 23))))) 253896427 3919406 (partC t9_3.val 247872) 16 244963 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def t9_5 := natK (bankPart (jn (blockL 0 24) (jn (blockL 0 25) (jn (blockL 0 26) (jn (blockL 0 27) (jn (blockL 0 28) (blockL 0 29)))))) 257815833 3743727 (partC t9_4.val 244963) 16 233983 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def t9_6 := natK (bankPart (jn (blockL 0 30) (jn (blockL 0 31) (jn (blockL 1 16) (jn (blockL 1 17) (blockL 1 18))))) 261559560 3965945 (partC t9_5.val 233983) 16 247872 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def t9_7 := natK (bankPart (blockL 1 19) 265525505 111485 (partC t9_6.val 247872) 16 6968 true false (Nat.ble (Nat.succ 265636990) (tg (Nat.succ 7864320))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem t9_4_pos : 1 ≤ t9_4.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem t9_5_pos : 1 ≤ t9_5.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem t9_6_pos : 1 ≤ t9_6.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem t9_7_pos : 1 ≤ t9_7.val := by
  decide +kernel

end PsiT9
