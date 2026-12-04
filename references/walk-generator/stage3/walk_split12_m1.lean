import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum.Prime
import Scratch.walk_split12_m0

namespace PsiB12
open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid
open scoped Classical

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp12_8 := natK (bankPart (jn (leafW 138) (jn (leafW 139) (jn (leafW 140) (jn (leafW 141) (jn (leafW 142) (jn (leafW 143) (jn (leafW 144) (jn (leafW 145) (jn (leafW 146) (jn (leafW 147) (jn (leafW 148) (jn (leafW 149) (jn (leafW 150) (jn (leafW 151) (jn (leafW 152) (jn (leafW 153) (leafW 154))))))))))))))))) 333678854 1949033 (partC bp12_7.val 482636) 4 487259 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp12_9 := natK (bankPart (jn (leafW 155) (jn (leafW 156) (jn (leafW 157) (jn (leafW 158) (jn (leafW 159) (jn (leafW 160) (jn (leafW 161) (jn (leafW 162) (jn (leafW 163) (jn (leafW 164) (jn (leafW 165) (jn (leafW 166) (jn (leafW 167) (jn (leafW 168) (jn (leafW 169) (jn (leafW 170) (jn (leafW 171) (jn (leafW 172) (leafW 173))))))))))))))))))) 335627887 1939953 (partC bp12_8.val 487259) 4 484989 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp12_10 := natK (bankPart (jn (leafW 174) (jn (leafW 175) (jn (leafW 176) (jn (leafW 177) (jn (leafW 178) (jn (leafW 179) (jn (leafW 180) (jn (leafW 181) (jn (leafW 182) (jn (leafW 183) (jn (leafW 184) (jn (leafW 185) (jn (leafW 186) (jn (leafW 187) (jn (leafW 188) (jn (leafW 189) (jn (leafW 190) (jn (leafW 191) (jn (leafW 192) (jn (leafW 193) (jn (leafW 194) (leafW 195)))))))))))))))))))))) 337567840 1997484 (partC bp12_9.val 484989) 4 499371 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp12_11 := natK (bankPart (jn (leafW 196) (jn (leafW 197) (jn (leafW 198) (jn (leafW 199) (jn (leafW 200) (jn (leafW 201) (jn (leafW 202) (jn (leafW 203) (jn (leafW 204) (jn (leafW 205) (jn (leafW 206) (jn (leafW 207) (jn (leafW 208) (jn (leafW 209) (jn (leafW 210) (jn (leafW 211) (jn (leafW 212) (jn (leafW 213) (jn (leafW 214) (jn (leafW 215) (jn (leafW 216) (jn (leafW 217) (jn (leafW 218) (leafW 219)))))))))))))))))))))))) 339565324 1937985 (partC bp12_10.val 499371) 4 484497 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp12_8_pos : 1 ≤ bp12_8.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp12_9_pos : 1 ≤ bp12_9.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp12_10_pos : 1 ≤ bp12_10.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp12_11_pos : 1 ≤ bp12_11.val := by
  decide +kernel

end PsiB12
