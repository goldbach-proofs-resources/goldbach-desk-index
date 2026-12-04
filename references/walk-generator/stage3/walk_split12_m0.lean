import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum.Prime
import Conjectures.Cuts.Task205278aa2a17617033c3bd76

namespace PsiB12
open Finset W11bKnots W11bMoment W11bDirichlet W11bAltRoom W11bPack W11bCDF
open ChebyshevRangeA94d ChebyshevRangeA94d.PsiHybrid
open scoped Classical

/-- tier cap of the bank literal layer (this module carries the engine) -/
abbrev pCap4 : ℕ := 1793966429

/-! PART 1 (side B): the computed side.  Definitions, data, instance, then the VALUES of the literal layer (they stand in front of all proofs, where little memory is in use) -/

/-! # PART B (architect B): the computed side - bank, convolutions, totals, pages

Kernel definitions.  Conventions: every function the kernel evaluates is written with the accelerated
functions `Nat.add`, `Nat.mul`, `Nat.shiftLeft`, .. and `Nat.rec`, `cond`; no `if` on propositions.
Numbers with digits: `W11bPack.pack s n f` (digit `i` of `s` bits is `f i`), `PsiHybrid.digit`,
`PsiHybrid.atomCode`.  T = the public module, E = the module it loads. -/

/-! ## B.1 Lanes -/

/-- `2^n - 1` -/
def lowMask (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 n) 1

/-- running sums of the `n` lanes of width `s`: lane `i` of the result = sum of the lanes `0..i`
    (equal to T's `W11bPack.prefixes x s n`) -/
noncomputable def pfx (x s n : ℕ) : ℕ :=
  W11bHighBank.quickSlice (ChebyshevRangeA94d.PsiPrefix.sumFields x s n) s 0 n

/-- lane `i` = `i` (`n` lanes of width `s`) -/
noncomputable def ixv (s n : ℕ) : ℕ := Nat.sub (pfx (repOnes s n) s n) (repOnes s n)

/-- lane `i` = `i^2` -/
noncomputable def sqv (s n : ℕ) : ℕ :=
  let v := Nat.add (Nat.shiftLeft (ixv s n) 1) (repOnes s n)
  Nat.sub (pfx v s n) v

/-- evaluate a truth value before it is passed on -/
def forceB {α : Type} (go : Bool → α) : Bool → α
  | true => go true
  | false => go false

/-! ### Butterflies on lanes of 16 bits (package P6b) -/

/-- full-lane mask of the lanes whose value in `d` has bit `b` (`o` = a one in every lane) -/
def bmask (o d b : ℕ) : ℕ := Nat.mul (Nat.land (Nat.shiftRight d b) o) 65535
/-- the lanes selected by the full-lane mask `m` move down by `s` bits; lanes that meet are added -/
def amove (x m s : ℕ) : ℕ := Nat.add (Nat.xor x (Nat.land x m)) (Nat.shiftRight (Nat.land x m) s)
/-- the same, lanes that meet are or-ed -/
def bmove (x m s : ℕ) : ℕ := Nat.lor (Nat.xor x (Nat.land x m)) (Nat.shiftRight (Nat.land x m) s)

/-- merging compress `cadd o stages b x d`: stage `b, b+1, ..` moves the lanes whose distance (lane of `d`)
    has bit `b` down by `2^b` lanes, values `x` and distances `d` together; values that meet are added -/
noncomputable def cadd (o : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ x _ => x)
    (fun _ next b x d =>
      next (Nat.succ b) (amove x (bmask o d b) (Nat.shiftLeft 16 b)) (bmove d (bmask o d b) (Nat.shiftLeft 16 b)))

/-- expand stage: the lanes with bit `b` set move up by `2^b` lanes -/
def estage (o v b : ℕ) : ℕ :=
  let t := Nat.land v (bmask o v b)
  Nat.lor (Nat.xor v t) (Nat.shiftLeft t (Nat.shiftLeft 16 b))
/-- expand `expd o stages v`: lanes are `2^15 + distance` (or 0); most significant distance bit first -/
noncomputable def expd (o : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun v => v) (fun b next v => next (estage o v b))

/-! ### Tags of many candidates at once (64-bit lanes, four interleaved sequences) -/

/-- 64-bit lanes `i`: `(a + b*i - c*i^2) >>> sh`, masked by `m`
    (`on` = ones, `ix` = lane indices, `cq` = `c` times the squares of the lane indices) -/
def seqT (on ix a b cq sh m : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul a on) (Nat.mul b ix)) cq) sh) m

/-- 16-bit lanes `j = 4*i + r` (`i < n4`, `r < 4`): `(a_r + b_r * i - c * i^2) >>> 48` -/
noncomputable def tags4 (n4 a0 b0 a1 b1 a2 b2 a3 b3 c : ℕ) : ℕ :=
  let on := repOnes 64 n4
  let ix := ixv 64 n4
  let cq := Nat.mul c (sqv 64 n4)
  let m := Nat.mul on 65535
  Nat.lor (Nat.lor (seqT on ix a0 b0 cq 48 m) (seqT on ix a1 b1 cq 32 (Nat.shiftLeft m 16)))
    (Nat.lor (seqT on ix a2 b2 cq 16 (Nat.shiftLeft m 32)) (seqT on ix a3 b3 cq 0 (Nat.shiftLeft m 48)))

/-- candidates of both classes mod 6: lane `j < 4*n4` holds `(d0 + d1*u - d2*u^2) >>> 48`, `u = 3*j + j % 2` -/
noncomputable def tagsH (n4 d0 d1 d2 : ℕ) : ℕ :=
  tags4 n4 d0 (Nat.mul 12 d1)
    (Nat.sub (Nat.add d0 (Nat.mul 4 d1)) (Nat.mul 16 d2)) (Nat.sub (Nat.mul 12 d1) (Nat.mul 96 d2))
    (Nat.sub (Nat.add d0 (Nat.mul 6 d1)) (Nat.mul 36 d2)) (Nat.sub (Nat.mul 12 d1) (Nat.mul 144 d2))
    (Nat.sub (Nat.add d0 (Nat.mul 10 d1)) (Nat.mul 100 d2)) (Nat.sub (Nat.mul 12 d1) (Nat.mul 240 d2))
    (Nat.mul 144 d2)

/-- one class: lane `i < 4*n4` holds `(al + be*i - ga*i^2) >>> 48` -/
noncomputable def tagsL (n4 al be ga : ℕ) : ℕ :=
  tags4 n4 al (Nat.mul 4 be)
    (Nat.sub (Nat.add al be) ga) (Nat.sub (Nat.mul 4 be) (Nat.mul 8 ga))
    (Nat.sub (Nat.add al (Nat.mul 2 be)) (Nat.mul 4 ga)) (Nat.sub (Nat.mul 4 be) (Nat.mul 16 ga))
    (Nat.sub (Nat.add al (Nat.mul 3 be)) (Nat.mul 9 ga)) (Nat.sub (Nat.mul 4 be) (Nat.mul 24 ga))
    (Nat.mul 16 ga)

/-! ## B.2 The tag function (package P6a)

Pages: `n <= NS = 24576` every integer is its own page; `NS < n <= NH` pages of `24 * 2^i` integers,
`i = log2 ((n-1)/NS)` (ratio page length / page start at most 1/1024; from the second sieve word on this is
`3072 * 2^e` integers = `2^(10+e)` candidates for the words `2^e <= w < 2^(e+1)`); `n > NH` (sieve words
22..169) pages of 98304 integers = 2^15 candidates.  Inside a page that starts at `n0`:
`tg (n0+u) = (base72 n0 + lin72 n0 * u - quad71 n0 * u^2) >>> 48`, a lower value of `2^24 * log (n0+u)`
(`log (1+x) >= x - x^2/2`).  KERNEL COST (measured): `rawBounds` 0.5 ms per call, so it is called once per
page, never per atom above `NS`.  `Nat.log2` is NOT accelerated by the kernel (0.2 ms on 22 bits, 0.7 ms
on 63 bits, unusable on big numbers): it is used on numbers below 2^12 only. -/

abbrev WORD : ℕ := 3145728
abbrev NS : ℕ := 24576
abbrev NH : ℕ := 69206016

/-- bounds of `10^30 * log 2` with 14 digits (E's `loTwo`, `hiTwo` have 9; almost all of the width of E's
    `rawBounds` comes from them) -/
def lo2 : ℕ := 693147180559940000000000000000
def hi2 : ℕ := 693147180559950000000000000000
/-- E's table of `10^30 * log (32 + k)` (`logBaseLo`, `logBaseHi`), rebuilt on `lo2`, `hi2` -/
def logBaseLo2 : ℕ → ℕ
  | 0 => 5*lo2
  | k+1 => logBaseLo2 k + ChebyshevRangeA94d.PsiWalkFive.logIncLo (32+k) 1
def logBaseHi2 : ℕ → ℕ
  | 0 => 5*hi2
  | k+1 => logBaseHi2 k + ChebyshevRangeA94d.PsiWalkFive.logIncHi (32+k) 1
/-- the 32 entries (128 bits each) of the two tables -/
def tabLo2 : ℕ := 0x344b30b88aac02c7ad94abb68a00000034177d8c78418245c1bf56613500000033e2f3293d8269b6da3088631d00000033ad8a7167403ace846fc032fc00000033773beba9a8abc1290eeca885000000333fffbc98617e06042122ebe90000003307cd9fd2ce15442d6c05353c00000032ce9ce095a48fd89c67a5184000000032946451a11879641388593ca400000032591a4460bb19e8631e7193b8000000321cb47f3fb90774fab24fe3a600000031df28331143e17ce837929e1900000031a069ef71ad2265dccbc8a7fc00000031606d9600e78e0567983973c5000000311f264c52b7ae97d2456edb3600000030dc866c6bb3c7fc28d34db0c200000030987f739c2d3b471caf479793000000305301ef830d7410c167d28744000000300bfd68fa629eab90c5ae7d7d0000002fc3604ca58c3d2a8e0f9ff3720000002f7917d0cd5e1774b0d3c399660000002f2d0fd828c736b83c4b9ea3060000002edf32d120194b4617b13453df0000002e8f6991055bb9590673167f300000002e3d9b2aa466f70876a11604100000002de9acbf70e9fdb9ee7ab238b20000002d93814a75c5afb1d24bd0c5df0000002d3af963fed79b8f7164bd0a030000002cdff2fcc2702f322e47025fb40000002c82490f0fca8638b0e6dd601e0000002c21d34438b16635c19861a77e0000002bbe658c09d2817ed1cea20000
def tabHi2 : ℕ := 0x344b30b88ab16c5574f2c417a400000034177d8c7846e9b28b41db97d800000033e2f3293d87cec18174f61c1b00000033ad8a7167459d2cd7c7a5a30400000033773beba9ae0b1e78e5e9cf02000000333fffbc9866da0170140d89db0000003307cd9fd2d36d6ea1b542b90f00000032ce9ce095a9e3b26f4738d60b00000032946451a11dc85a2e937324e800000032591a4460c06350dfb7265584000000321cb47f3fbe4a8b130a134fad00000031df283311491d5c16d77c162300000031a069ef71b25603fb3b5038e600000031606d9600ecb82b90c9099b54000000311f264c52bccdd9be244453be00000030dc866c6bb8daada2bd27202100000030987f739c323f6f1d31fb75a1000000305301ef8312675992d016d090000000300bfd68fa677e4f3b103809010000002fc3604ca59105da8e805097c10000002f7917d0cd62c53bb71fa8c2750000002f2d0fd828cbc4d4448cda93b70000002edf32d1201db3f8b47376ebbf0000002e8f6991055ff5aafcb520b9540000002e3d9b2aa46afe7cdd492a215f0000002de9acbf70edc5ebbabf229bdc0000002d93814a75c92bd4f796c9ea5b0000002d3af963fedabbcc4a242a28230000002cdff2fcc272dfce7954b24e560000002c82490f0fccae7c9ee6edf8da0000002c21d34438b2e6f4b3503c76af0000002bbe658c09d333218dfd670000
/-- bounds of `10^30 * log n`: E's `rawBounds` with the sharper table -/
def raw2 (n : ℕ) : ℕ × ℕ :=
  let b := n.log2-5
  let d := 2^b
  let m := n/d
  let t := n % d
  (b*lo2 + ChebyshevRangeA94d.PsiLogGrid.tableEntry tabLo2 (m-32) + ChebyshevRangeA94d.PsiWalkFive.logIncLo (m*d) t,
   b*hi2 + ChebyshevRangeA94d.PsiLogGrid.tableEntry tabHi2 (m-32) + ChebyshevRangeA94d.PsiWalkFive.logIncHi (m*d) t)
/-- lower value of `2^72 * log n` from `raw2` (unit `D = 10^30`), moved up by `2^43` (1/32 of a tag), so that
    the tag is the floor of a value between `2^24 log n - (error of raw2 and of the page line)` + 1/32 -/
noncomputable def base72 (n : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.mul 4722366482869645213696 (raw2 n).1) ChebyshevRangeA94d.PsiWalkFive.D) 8796093022208
/-- `floor (2^72 / n)` -/
def lin72 (n : ℕ) : ℕ := Nat.div 4722366482869645213696 n
/-- `ceil (2^71 / n^2)` -/
def quad71 (n : ℕ) : ℕ := Nat.div (Nat.add 2361183241434822606848 (Nat.pred (Nat.mul n n))) (Nat.mul n n)
/-- lower value of `2^72 * log (n0 + u)` for small `u / n0` -/
noncomputable def phase (n0 u : ℕ) : ℕ :=
  Nat.sub (Nat.add (base72 n0) (Nat.mul (lin72 n0) u)) (Nat.mul (quad71 n0) (Nat.mul u u))

noncomputable def pageLen (n : ℕ) : ℕ :=
  cond (Nat.ble n NS) 1
    (cond (Nat.ble n NH) (Nat.shiftLeft 24 (Nat.log2 (Nat.div (Nat.pred n) NS))) 98304)
/-- first integer of the page of `n` -/
noncomputable def pageStart (n : ℕ) : ℕ := Nat.succ (Nat.mul (pageLen n) (Nat.div (Nat.pred n) (pageLen n)))
/-- THE TAG FUNCTION: `tg n - 1/32 <= 2^24 * log n < tg n + 1` (385 <= n < 2^31) -/
noncomputable def tg (n : ℕ) : ℕ := Nat.shiftRight (phase (pageStart n) (Nat.sub n (pageStart n))) 48

/-- start phase of the page at `n0` relative to its first tag (48 fraction bits) -/
noncomputable def c0 (n0 : ℕ) : ℕ := Nat.land (base72 n0) 281474976710655
/-! ## B.3 The bank (packages P6c, P6d, P6e) -/

/-- `x` is the histogram of the atoms in `(lo, hi]` with 16-bit digits: digit `k` = number of atoms with
    tag `base + k`; no atom of the range has a tag below `base` -/
def IsBank (lo hi base x : ℕ) : Prop :=
  x = atomCode (roughRange 562 lo hi) (fun a => tg a - base) 16 ∧ ∀ a ∈ roughRange 562 lo hi, base ≤ tg a

/-- number of candidates `J` with `3*J + J % 2 <= U` -/
def jcap (U : ℕ) : ℕ := Nat.add (Nat.succ (Nat.mul 2 (Nat.div U 6))) (Nat.div (Nat.mod U 6) 4)
/-- number of candidates of the sieve word at `a` that are at most `pCap4` -/
def jv (a : ℕ) : ℕ :=
  cond (Nat.ble (Nat.add a WORD) pCap4) 1048576 (cond (Nat.ble pCap4 a) 0 (jcap (Nat.pred (Nat.sub pCap4 a))))
/-- rough flags of the candidates of the word at `a` (bit `J` <-> `a + 3*J + 1 + J % 2`), cut at `pCap4` -/
noncomputable def wbits (a : ℕ) : ℕ := Nat.land (W11bPairs.sieve a) (lowMask (jv a))
/-- cut point of the word level: `min (WORD * w) pCap4` -/
def cpW (w : ℕ) : ℕ := cond (Nat.ble (Nat.mul WORD w) pCap4) (Nat.mul WORD w) pCap4

/-- binary assembly of leaves `(value, base)`: `tree leaf d i` joins the leaves `[i*2^d, (i+1)*2^d)`; the
    upper half is moved up by 16 * (difference of the bases); the base is that of the first leaf -/
noncomputable def tree (leaf : ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun i => leaf i)
    (fun _ go i =>
      let l := go (Nat.mul 2 i)
      let r := go (Nat.succ (Nat.mul 2 i))
      (Nat.add l.1 (Nat.shiftLeft r.1 (Nat.mul 16 (Nat.sub r.2 l.2))), l.2))

/-- a page atom by atom: `pageS bits d0 d1 d2 cnt acc` adds `2^(64 + 16*t) + 1` to `acc` for every flagged
    candidate `j < cnt` (`t = (d0 + d1*u - d2*u^2) >>> 48`, `u = 3*j + j % 2`, its relative tag).  The histogram
    is the result `>>> 64`; the low 64 bits are a counter on top of the start value.  (The counter is there
    for the kernel: its cache hashes a big numeral by its lowest 64 bits, and accumulators that agree there
    make every lookup linear in the number of accumulators.) -/
noncomputable def pageS (bits d0 d1 d2 : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun j go acc =>
      cond (Nat.beq (Nat.land (Nat.shiftRight bits j) 1) 1)
        (let u := Nat.add (Nat.mul 3 j) (Nat.mod j 2)
         W11bPhase.forceNat (fun acc' => go acc')
           (Nat.succ (Nat.add acc (Nat.shiftLeft 1 (Nat.add 64 (Nat.mul 16
             (Nat.shiftRight (Nat.sub (Nat.add d0 (Nat.mul d1 u)) (Nat.mul d2 (Nat.mul u u))) 48)))))))
        (go acc))
/-- the same with the tag `tg n` of every atom itself (`n = n1 + 3*j + j % 2`), relative to `b` -/
noncomputable def rowLoop (n1 b bits : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun j go acc =>
      cond (Nat.beq (Nat.land (Nat.shiftRight bits j) 1) 1)
        (W11bPhase.forceNat (fun acc' => go acc')
          (Nat.succ (Nat.add acc (Nat.shiftLeft 1 (Nat.add 64 (Nat.mul 16
            (Nat.sub (tg (Nat.add n1 (Nat.add (Nat.mul 3 j) (Nat.mod j 2)))) b)))))))
        (go acc))

/-- one high page: `r` = rough flags of its 2^15 candidates (candidate `j` is `n0 + 3*j + j % 2`), relative
    tag quadratic `(d0, d1, d2)`; digit `k` = number of rough candidates with relative tag `k` -/
noncomputable def pageH (r d0 d1 d2 : ℕ) : ℕ :=
  cadd (repOnes 16 32768) 15 0 (W11bPack.widen 1 16 15 1 r) (Nat.sub (ixv 16 32768) (tagsH 8192 d0 d1 d2))
/-- page `p` of the high word at `a` with flags `X`: (histogram relative to its first tag, first tag) -/
noncomputable def leafH (X a p : ℕ) : ℕ × ℕ :=
  let n0 := Nat.succ (Nat.add a (Nat.mul 98304 p))
  let bb := base72 n0
  (pageH (W11bHighBank.quickSlice X 1 (Nat.mul 32768 p) 32768) (Nat.land bb 281474976710655) (lin72 n0) (quad71 n0),
   Nat.shiftRight bb 48)
/-- high word `w` (22 <= w <= 169): 32 pages; (histogram, first tag) -/
noncomputable def wordH (w : ℕ) : ℕ × ℕ :=
  let a := Nat.mul WORD w
  tree (leafH (wbits a) a) 5 0

/-- one class of a low page: `xs` = flags, the class at the even bits; `2^lg` candidates; phase
    `al + be*i - ga*i^2` of candidate `i`; `nt` tag lanes; lane `k` of the result = 1 if a rough candidate
    of the class has relative tag `k`, else 0 -/
noncomputable def classL (xs lg nt al be ga : ℕ) : ℕ :=
  let m := Nat.shiftLeft 1 lg
  let o := repOnes 16 nt
  let dl := Nat.sub (tagsL (Nat.shiftRight m 2) al be ga) (ixv 16 m)
  let rs := W11bPack.widen 2 16 lg 1 (W11bPack.stripe 1 m 0 xs)
  Nat.land (Nat.shiftRight (expd o 15 (Nat.land (Nat.lor dl (Nat.mul (repOnes 16 m) 32768)) (Nat.mul rs 65535))) 15) o
/-- low page: `2^(lg+1)` candidates from bit `j0` (even) of `X`; candidate `j` is `n0 + 3*j + j % 2` -/
noncomputable def pageL (X j0 lg nt d0 d1 d2 : ℕ) : ℕ :=
  Nat.add (classL (Nat.shiftRight X j0) lg nt d0 (Nat.mul 6 d1) (Nat.mul 36 d2))
    (classL (Nat.shiftRight X (Nat.succ j0)) lg nt (Nat.sub (Nat.add d0 (Nat.mul 4 d1)) (Nat.mul 16 d2))
      (Nat.sub (Nat.mul 6 d1) (Nat.mul 48 d2)) (Nat.mul 36 d2))
/-- low block `j` (16 <= j < 32) of the octave `e` (0 <= e <= 4; for e = 4 only j < 22): the integers
    `(196608 * 2^e * j, 196608 * 2^e * (j+1)]` in 64 pages of `2^(10+e)` candidates; (histogram, first tag) -/
noncomputable def blockL (e j : ℕ) : ℕ × ℕ :=
  let lo := Nat.mul (Nat.shiftLeft 196608 e) j
  let X := wbits (Nat.mul WORD (Nat.div lo WORD))
  let j0 := Nat.div (Nat.mod lo WORD) 3
  tree (fun q =>
      let n0 := Nat.succ (Nat.add lo (Nat.mul (Nat.shiftLeft 3072 e) q))
      let bb := base72 n0
      (pageL X (Nat.add j0 (Nat.shiftLeft q (Nat.add 10 e))) (Nat.add 9 e) 16448 (Nat.land bb 281474976710655)
         (lin72 n0) (quad71 n0),
       Nat.shiftRight bb 48)) 6 0

/-- page `q` (1024 <= q < 2048) of the octave `i` (0 <= i <= 6) of the first sieve word: the integers
    `(24 * 2^i * q, 24 * 2^i * (q+1)]`, `8 * 2^i` candidates; atom by atom for `i < 4`, in lanes (as a low
    page, 16640 tag lanes: the tags of a page stay below `16384 * (1 + 4/384) + 2`) for `i >= 4` (measured:
    30 to 40 us per candidate against 3.5 ms per page); (histogram, first tag) -/
noncomputable def leafS (i q : ℕ) : ℕ × ℕ :=
  let cnt := Nat.shiftLeft 8 i
  let n0 := Nat.succ (Nat.mul (Nat.shiftLeft 24 i) q)
  let bb := base72 n0
  (cond (Nat.blt i 4)
     (Nat.shiftRight (pageS (W11bHighBank.quickSlice (W11bPairs.sieve 0) 1 (Nat.mul cnt q) cnt)
       (Nat.land bb 281474976710655) (lin72 n0) (quad71 n0) cnt (Nat.shiftLeft n0 20)) 64)
     (pageL (W11bPairs.sieve 0) (Nat.mul cnt q) (Nat.add 2 i) 16640 (Nat.land bb 281474976710655) (lin72 n0) (quad71 n0)),
   Nat.shiftRight bb 48)
/-- row `rho` (2 <= rho < 128) of the first sieve word: the integers `(192*rho, 192*rho + 192]` (all at most
    `NS`), every atom with its own tag; (histogram, base = tag of the first integer minus 1) -/
noncomputable def rowLeaf (rho : ℕ) : ℕ × ℕ :=
  let n1 := Nat.succ (Nat.mul 192 rho)
  let b := Nat.pred (tg n1)
  (Nat.shiftRight (rowLoop n1 b (W11bHighBank.quickSlice (W11bPairs.sieve 0) 1 (Nat.mul 64 rho) 64) 64
     (Nat.shiftLeft n1 20)) 64, b)

/-- leaf of the word level (`w >= 16`) -/
noncomputable def leafW (w : ℕ) : ℕ × ℕ :=
  cond (Nat.blt w 22) (blockL 4 w) (cond (Nat.blt w 571) (wordH w) (0, 4294967296))
/-- segment `k` (7 <= k <= 27): the atoms in `(3*2^k, min (3*2^(k+1)) pCap4]`; (histogram, base) -/
noncomputable def segExpr (k : ℕ) : ℕ × ℕ :=
  cond (Nat.blt k 13) (tree rowLeaf (Nat.sub k 6) 1)
    (cond (Nat.blt k 20) (tree (leafS (Nat.sub k 13)) 10 1)
      (cond (Nat.blt k 24) (tree (blockL (Nat.sub k 20)) 4 1) (tree leafW (Nat.sub k 20) 1)))

/-- digits `[t, t+len)` (absolute tags) of a histogram `x` whose digit 0 has the tag `base` -/
def cutSeg (x base t len : ℕ) : ℕ :=
  cond (Nat.ble base t)
    (Nat.land (Nat.shiftRight x (Nat.mul 16 (Nat.sub t base))) (lowMask (Nat.mul 16 len)))
    (Nat.shiftLeft (Nat.land x (lowMask (Nat.mul 16 (Nat.sub (Nat.add t len) base)))) (Nat.mul 16 (Nat.sub base t)))
/-- sum of the cuts of the histograms `seg k0 .. seg (k0+n-1)` (pairs (histogram, base)) -/
noncomputable def sumSeg (seg : ℕ → ℕ × ℕ) (t len k0 : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i acc =>
      let s := seg (Nat.add k0 i)
      let v := cutSeg s.1 s.2 t len
      cond (Nat.beq v 0) acc (Nat.add acc v))
/-- THE BANK: digits `[t, t+len)` of the histogram of all atoms `<= pCap4` by tag -/
noncomputable def bankSlice (t len : ℕ) : ℕ := sumSeg segExpr t len 7 29


/-! ## B.10 The folded bank: parts and pieces -/

/-- join of consecutive groups of leaf units (histogram, base) -/
noncomputable def jn (u r : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.add u.1 (Nat.shiftLeft r.1 (Nat.mul 16 (Nat.sub r.2 u.2))), u.2)
/-- fold: the sub-ranges `0 .. c-1` of `h` digits of `X`; sub-range `j` in the bits `b*j ..` of the lanes -/
noncomputable def ovF (b h X : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun j acc => Nat.add acc (Nat.shiftLeft (W11bHighBank.quickSlice X 16 (Nat.mul j h) h) (Nat.mul b j)))
/-- one stage of the unfolding: `Y` has `H` lanes with fields of `f` bits (`pat`: the even fields of a lane);
    the odd fields move up by `H` lanes -/
def unfS (Y H f pat : ℕ) : ℕ :=
  let A := Nat.land Y (Nat.div (Nat.shiftLeft pat (Nat.mul 16 H)) 65535)
  Nat.add A (Nat.shiftLeft (Nat.sub Y A) (Nat.sub (Nat.mul 16 H) f))
/-- unfolding of `c` sub-ranges of `h` digits (c = 1, 2, 4, 8, 16) -/
def unfO (c h O : ℕ) : ℕ :=
  cond (Nat.beq c 16)
    (unfS (unfS (unfS (unfS O h 1 21845) (Nat.mul 2 h) 2 13107) (Nat.mul 4 h) 4 3855) (Nat.mul 8 h) 8 255)
    (cond (Nat.beq c 8) (unfS (unfS (unfS O h 2 13107) (Nat.mul 2 h) 4 3855) (Nat.mul 4 h) 8 255)
      (cond (Nat.beq c 4) (unfS (unfS O h 4 3855) (Nat.mul 2 h) 8 255)
        (cond (Nat.beq c 2) (unfS O h 8 255) O)))
def partO (l h : ℕ) : ℕ := Nat.land l (lowMask (Nat.mul 16 h))
def partC (l h : ℕ) : ℕ := Nat.land (Nat.shiftRight l (Nat.mul 16 h)) 65535
/-- part of a cell of the bank: the digits `[a, a+n)` of the joined units `J` (plus `cin` at the digit 0), folded
    `c` times; above the `h` lanes: the digit of `J` at the tag `a+n` (carry for the next part) and a flag.
    `dl`: no digit of `J` below `a`; `dh`: no digit of `J` above `a+n`; `ok`: conditions at the ends of a cell.
    0 if a condition fails or the stored number does not give the digits and the carry back -/
noncomputable def bankPart (J : ℕ × ℕ) (a n cin c h : ℕ) (dl dh ok : Bool) : ℕ :=
  let X := Nat.add (cutSeg J.1 J.2 a n) cin
  let cy := W11bHighBank.quickSlice J.1 16 (Nat.sub (Nat.add a n) J.2) 1
  let L := Nat.add (ovF (Nat.div 16 c) h X c) (Nat.shiftLeft (Nat.add 65536 cy) (Nat.mul 16 h))
  cond (Bool.and ok (Bool.and (cond dl (Nat.beq (Nat.land J.1 (lowMask (Nat.mul 16 (Nat.sub a J.2)))) 0) true)
      (Bool.and (cond dh (Nat.beq (Nat.shiftRight J.1 (Nat.mul 16 (Nat.sub (Nat.succ (Nat.add a n)) J.2))) 0) true)
        (Bool.and (Nat.beq (unfO c h (partO L h)) X) (Nat.beq (partC L h) cy))))) L 0
/-- two consecutive ranges of digits: `y` stands `s` bits above `x` -/
noncomputable def catP (x y s : ℕ) : ℕ := Nat.add x (Nat.shiftLeft y s)
/-- folded literal of a number `X` that is not 0; 0 if the unfolding does not give `X` back -/
noncomputable def foldLit (c h X : ℕ) : ℕ :=
  let L := Nat.add (ovF (Nat.div 16 c) h X c) (Nat.shiftLeft 1 (Nat.mul 16 h))
  cond (Bool.and (Nat.ble 1 X) (Nat.beq (unfO c h (partO L h)) X)) L 0


structure LMem (x : List ℕ) where
  val : List ℕ
  sound : val = x
structure PM (x : ℕ × ℕ) where
  v : ℕ
  b : ℕ
  sound : (v, b) = x
abbrev linkTy {x : ℕ} (m : W11bLow.Memo x) : Prop := m.val = x
abbrev linkLM {x : List ℕ} (m : LMem x) : Prop := m.val = x
abbrev linkPM {x : ℕ × ℕ} (m : PM x) : Prop := (m.v, m.b) = x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
/-- literal of a number -/
noncomputable def natK (x : ℕ) (m : W11bLow.Memo x := by
    refine ⟨?v, ?h⟩
    case h =>
      show ?v = ?X
      refine (?L : linkTy (W11bLow.Memo.mk ?v (by with_unfolding_all conv => rhs; whnf : ?v = ?X)))
      decide +kernel) : W11bLow.Memo x := m
set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
/-- literal of a list of numbers -/

def p6f_unit (lo hi : ℕ) (J : ℕ × ℕ) : Prop :=
  384 ≤ lo ∧ lo < hi ∧ hi ≤ pCap4 ∧ IsBank lo hi J.2 J.1 ∧ J.2 ≤ tg (lo + 1) ∧ tg (lo + 1) ≤ J.2 + 1 ∧
    (hi = pCap4 ∨ hi + 1 ≤ 8388608 * (hi - lo))

def p6f_below (lo a c : ℕ) : Prop :=
  (∀ x ∈ roughRange 562 384 lo, tg x ≤ a) ∧ occ (roughRange 562 384 lo) tg a = c

def p6f_above (hi b : ℕ) : Prop := ∀ x ∈ roughRange 562 hi pCap4, b ≤ tg x

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp12_0 := natK (bankPart (jn (leafW 56) (jn (leafW 57) (jn (leafW 58) (jn (leafW 59) (jn (leafW 60) (jn (leafW 61) (leafW 62))))))) 318764388 1759133 0 4 439784 false true (Nat.blt (Nat.succ (tg 176160768)) 318764388))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp12_1 := natK (bankPart (jn (leafW 63) (jn (leafW 64) (jn (leafW 65) (jn (leafW 66) (jn (leafW 67) (jn (leafW 68) (leafW 69))))))) 320523521 1767656 (partC bp12_0.val 439784) 4 441914 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp12_2 := natK (bankPart (jn (leafW 70) (jn (leafW 71) (jn (leafW 72) (jn (leafW 73) (jn (leafW 74) (jn (leafW 75) (jn (leafW 76) (leafW 77)))))))) 322291177 1815523 (partC bp12_1.val 441914) 4 453881 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp12_3 := natK (bankPart (jn (leafW 78) (jn (leafW 79) (jn (leafW 80) (jn (leafW 81) (jn (leafW 82) (jn (leafW 83) (jn (leafW 84) (jn (leafW 85) (leafW 86))))))))) 324106700 1832060 (partC bp12_2.val 453881) 4 458015 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp12_4 := natK (bankPart (jn (leafW 87) (jn (leafW 88) (jn (leafW 89) (jn (leafW 90) (jn (leafW 91) (jn (leafW 92) (jn (leafW 93) (jn (leafW 94) (jn (leafW 95) (jn (leafW 96) (leafW 97))))))))))) 325938760 1997484 (partC bp12_3.val 458015) 4 499371 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp12_5 := natK (bankPart (jn (leafW 98) (jn (leafW 99) (jn (leafW 100) (jn (leafW 101) (jn (leafW 102) (jn (leafW 103) (jn (leafW 104) (jn (leafW 105) (jn (leafW 106) (jn (leafW 107) (jn (leafW 108) (leafW 109)))))))))))) 327936244 1937985 (partC bp12_4.val 499371) 4 484497 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp12_6 := natK (bankPart (jn (leafW 110) (jn (leafW 111) (jn (leafW 112) (jn (leafW 113) (jn (leafW 114) (jn (leafW 115) (jn (leafW 116) (jn (leafW 117) (jn (leafW 118) (jn (leafW 119) (jn (leafW 120) (jn (leafW 121) (leafW 122))))))))))))) 329874229 1874082 (partC bp12_5.val 484497) 4 468521 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
noncomputable def bp12_7 := natK (bankPart (jn (leafW 123) (jn (leafW 124) (jn (leafW 125) (jn (leafW 126) (jn (leafW 127) (jn (leafW 128) (jn (leafW 129) (jn (leafW 130) (jn (leafW 131) (jn (leafW 132) (jn (leafW 133) (jn (leafW 134) (jn (leafW 135) (jn (leafW 136) (leafW 137))))))))))))))) 331748311 1930543 (partC bp12_6.val 468521) 4 482636 true true true)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp12_0_pos : 1 ≤ bp12_0.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp12_1_pos : 1 ≤ bp12_1.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp12_2_pos : 1 ≤ bp12_2.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp12_3_pos : 1 ≤ bp12_3.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp12_4_pos : 1 ≤ bp12_4.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp12_5_pos : 1 ≤ bp12_5.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp12_6_pos : 1 ≤ bp12_6.val := by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem bp12_7_pos : 1 ≤ bp12_7.val := by
  decide +kernel

end PsiB12
