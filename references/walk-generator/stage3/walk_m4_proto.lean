import Scratch.walk_smalltier_bankA
import Scratch.walk_smalltier_bankB1a
import Scratch.walk_split12_asm

namespace M4Proto
open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid
open scoped Classical

/-- free monoid helpers (copied from Task875e, generic) -/
def lowMask (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 n) 1
noncomputable def catP2 (x y s : ℕ) : ℕ := Nat.add x (Nat.shiftLeft y s)
def partO2 (l h : ℕ) : ℕ := Nat.land l (lowMask (Nat.mul 16 h))

/-! The product layer of Task875e (B.4), verbatim; `mhi`/`msel` from `EX = 12`, `NM = 65600000`. -/
noncomputable def hiMask (E n : ℕ) : ℕ :=
  Nat.div (Nat.shiftLeft (Nat.sub 65536 (Nat.shiftLeft 1 E)) (Nat.mul 16 n)) 65535
/-- the top digit of each of `n` fields of 64 bits (one shift and one division) -/
noncomputable def selMask (n : ℕ) : ℕ :=
  Nat.div (Nat.shiftLeft 18446462598732840960 (Nat.mul 64 n)) 18446744073709551615
/-- sum of the 16-bit digits of `x` (digits below 2^14, sum below 2^64 - 1) -/
def dsum (sel x : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.mod (Nat.land (Nat.mul x 281479271743489) sel) 18446744073709551615) 65536)
    18446744073709551615
/-- `p = x * y` has had no carry between digits: the digits of `x`, `y`, `p` are small (`hi`) and the digit
    sum of `p` is the product of the digit sums -/
def certOK (hi sel x y p : ℕ) : Bool :=
  Bool.and (Nat.beq (Nat.land x hi) 0) (Bool.and (Nat.beq (Nat.land y hi) 0) (Bool.and (Nat.beq (Nat.land p hi) 0)
    (Nat.beq (dsum sel p) (Nat.mul (dsum sel x) (dsum sel y)))))
/-- the whole product (0 if the certificate fails) -/
def pfull (hi sel x y : ℕ) : ℕ :=
  let p := Nat.mul x y
  cond (certOK hi sel x y p) p 0
/-- (number, first moment) of the `8*nt` digits of 16 bits of `x` -/
def tot16 (nt x : ℕ) : ℕ × ℕ :=
  W11bPack.combineParity (W11bPack.bigFold nt (W11bPack.stripe 16 (Nat.mul 4 nt) 0 x))
    (W11bPack.bigFold nt (W11bPack.stripe 16 (Nat.mul 4 nt) 1 x))
/-- (number, first moment) of the 16-bit digits of `x`, all below 2^13; `sel` = the top digits of the 64-bit
    fields.  With `M = 2^64 - 1`: field `j` of `A` holds `a_j = d_(4j) + .. + d_(4j+3)` at its top digit, and
    `A mod M^2`, times `2^16`, `mod M^2` is `S + M (S + T)` with `S = sum a_j`, `T = sum j a_j`
    (`2^(64 j) = 1 + j M mod M^2`); `B` holds `b_j = d_(4j+1) + 2 d_(4j+2) + 3 d_(4j+3)`; the first moment
    is `4 T + sum b_j` -/
def totS (sel x : ℕ) : ℕ × ℕ :=
  let A := Nat.land (Nat.mul x 281479271743489) sel
  let B := Nat.land (Nat.mul x 4295098371) sel
  let r := Nat.mod (Nat.mul (Nat.mod A 340282366920938463426481119284349108225) 65536) 340282366920938463426481119284349108225
  let S := Nat.mod r 18446744073709551615
  (S, Nat.add (Nat.mul 4 (Nat.sub (Nat.div r 18446744073709551615) S))
        (Nat.mod (Nat.mul (Nat.mod B 18446744073709551615) 65536) 18446744073709551615))
/-- window of a product: digits `[o, o + W - up)` of `x * y` at the digits `[up, W)`; bit `16*W` = 1 (flag of
    the certificate); bits `16*W + 64 ..`: number (128 bits) and first moment of the digits below `o`
    (by `totS`; the last argument is not used).  0 if the certificate fails. -/
def pwin (hi sel x y o up W _nt : ℕ) : ℕ :=
  let p := Nat.mul x y
  cond (certOK hi sel x y p)
    (let tot := totS sel (Nat.land p (lowMask (Nat.mul 16 o)))
     Nat.add
      (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight p (Nat.mul 16 o)) (lowMask (Nat.mul 16 (Nat.sub W up)))) (Nat.mul 16 up))
        (Nat.shiftLeft 1 (Nat.mul 16 W)))
      (Nat.shiftLeft (Nat.add tot.1 (Nat.shiftLeft tot.2 128)) (Nat.add (Nat.mul 16 W) 64)))
    0

noncomputable def mhi : ℕ := hiMask 12 65600000
noncomputable def msel : ℕ := selMask (Nat.succ (Nat.div 65600000 4))

/-- prototype: one plan product of the real worst-case size.  Modeled on `v2_0` of Task875e:
left piece = cell 5 (`[5*CW, 6*CW)`, `PsiB48.pcv5`, CW digits, ~5.6e2 atoms), right slice =
`[11*CW, 12*CW + WN)` = cell 11 ++ `WN` digits of cell 12 (`CW + WN` digits); `u + a = 16*CW`,
so the window `[KS, KS+WN)` starts at digit `CW` of the product. -/
noncomputable def m4left : ℕ := PsiB48.pcv5
noncomputable def m4right : ℕ := catP2 (PsiB911.pcv11) (partO2 (PsiB12.pcv12s) 12296720) (Nat.mul 16 26563699)
noncomputable def m4prod : ℕ := pwin mhi msel m4left m4right 26563699 0 12296720 1

/-! the kernel check: the literal is not 0 (i.e. the certificate held and the window was stored) -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem m4prod_pos : 1 ≤ m4prod := by
  decide +kernel

end M4Proto
