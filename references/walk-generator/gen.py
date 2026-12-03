#!/usr/bin/env python3
"""Generator skeleton for a "W11b ψ-interval walk" atom file.

Companion to WALK-GENERATOR-SPEC.md.  Two halves:

  PART A  (VALIDATED here)   row end states (u,v): the 5 big integers of one `make3`
                             record.  Pure ℕ arithmetic, no bank/page data needed.
  PART B  (STUB, documented) new constants, the bank literal layer, the section cache,
                             the page-group literals, the row emission and the
                             composition trees.  These need the bank histogram and a
                             Lean compile to validate (see the SPEC, §4).

Run:
  python3 gen.py validate          # checks the (u,v) chain of an accepted atom
  python3 gen.py plan 1e12 1e13    # prints a cut/file plan for the given x-interval

The kernel types are ℕ = arbitrary-precision naturals.  Python `int` is the same
mathematics; the ONLY danger is silently using a different semantics:

  * `Nat.sub`      = truncated subtraction  -> helper `nsub`
  * `Nat.div`      = floor division         -> Python `//` (identical for ℕ)
  * `Nat.mod`      = remainder              -> Python `%`
  * `Nat.shiftRight`, `Nat.shiftLeft`       -> `>>`, `<<`
  * `Nat.log2 n`   = floor(log2 n)          -> `n.bit_length()-1` (for n ≥ 1)
  * `ceilQuot x d` = (x+d-1)/d              -> `cdq`
Never use floats anywhere in the data path.
"""

from __future__ import annotations
import sys

try:
    import numpy as np
except ImportError:  # numpy only speeds up the 562-rough sieve
    np = None

# --------------------------------------------------------------------------------------
# 0. Layer-1 constants (from the trusted, built module Taska94d632967570e9e5d4aeac8)
# --------------------------------------------------------------------------------------
D = 10 ** 30                       # Taska94:111
GRID = 1 << 20                     # gridScale, Taska94:3697
FRAC = 1 << 24                     # fracScale, Taska94:8248
F = 1 << 24                        # F*S = 2^46, base.lean:5607
LO_TWO = 693147180300000000000000000000    # Taska94:3625
HI_TWO = 693147180800000000000000000000    # Taska94:3626
GUARD_CONST_SQ = 9715284743028736          # Taska94:8137 = (2*2^20*47)^2, roomCheck*
SP = 3145728                       # slot width in x = 3*2^20
SLOTS_PER_ROW = 64                 # every accepted row uses make3 ... 64 ...
K0_LOW = 2049                      # tight4 hypothesis (n ≥ 2049)
B_LIMIT_40 = 1 << 40               # tight4 / powTop_spec: B < 2^40 (see SPEC §3.2)

# Taska94:3658 / :3660 — 32 entries of 128 bits: D*log(32+k) lower / upper
LOG_LOW_TABLE = int(
    "344b30b844370ccfc8a579b68a00000034177d8c31cc8c4ddcd024613500000033e2f328f70d73bef54156631d000000"
    "33ad8a7120cb44d69f808e32fc00000033773beb6333b5c9441fbaa885000000333fffbc51ec880e1f31f0ebe9000000"
    "3307cd9f8c591f4c487cd3353c00000032ce9ce04f2f99e0b778731840000000329464515aa3836c2e99273ca4000000"
    "32591a441a4623f07e2f3f93b8000000321cb47ef944117d15c31de3a600000031df2832caceeb850348609e19000000"
    "31a069ef2b382c6df7dc96a7fc00000031606d95ba72980d82a90773c5000000311f264c0c42b89fed563cdb36000000"
    "30dc866c253ed20443e41bb0c200000030987f7355b8454f37c0159793000000305301ef3c987e18dc78a08744000000"
    "300bfd68b3eda8b3abd67c7d7d0000002fc3604c5f174732a9206df3720000002f7917d086e9217ccbe4919966000000"
    "2f2d0fd7e25240c0575c6ca3060000002edf32d0d9a4554e32c20253df0000002e8f6990bee6c3612183e47f30000000"
    "2e3d9b2a5df2011091b1e404100000002de9acbf2a7507c2098b8038b20000002d93814a2f50b9b9ed5c9ec5df000000"
    "2d3af963b862a5978c758b0a030000002cdff2fc7bfb393a4957d05fb40000002c82490ec9559040cbf7ab601e000000"
    "2c21d343f23c703ddca92fa77e0000002bbe658bc35d8b86ecdf700000",
    16)   # [table] tolerate wrap
LOG_HIGH_TABLE = int(
    "344b30b8cbc23ced42815d17a400000034177d8cb957ba4a58d07497d800000033e2f3297e989f594f038f1c1b000000"
    "33ad8a71a8566dc4a5563ea30400000033773bebeabedbb6467482cf02000000333fffbcd977aa993da2a689db000000"
    "3307cda013e43e066f43dbb90f00000032ce9ce0d6bab44a3cd5d1d60b00000032946451e22e98f1fc220c24e8000000"
    "32591a44a1d133e8ad45bf5584000000321cb47f80cf1b22e098ac4fad00000031df28335259edf3e466151623000000"
    "31a069efb2c3269bc8c9e938e600000031606d9641fd88c35e57a29b54000000311f264c93cd9e718bb2dd53be000000"
    "30dc866cacc9ab45704bc0202100000030987f73dd431006eac09475a1000000305301efc42337f1605eafd090000000"
    "300bfd693b784ee7089ed109010000002fc3604ce6a1d6725c0ee997c10000002f7917d10e7395d384ae41c275000000"
    "2f2d0fd869dc956c121b7393b70000002edf32d1612e849082020febbf0000002e8f69914670c642ca43b9b954000000"
    "2e3d9b2ae57bcf14aad7c3215f0000002de9acbfb1fe9683884dbb9bdc0000002d93814ab6d9fc6cc52562ea5b000000"
    "2d3af9643feb8c6417b2c328230000002cdff2fd0383b06646e34b4e560000002c82490f50dd7f146c7586f8da000000"
    "2c21d34479c3b78c80ded576af0000002bbe658c4ae403b95b8c000000",
    16)

# --------------------------------------------------------------------------------------
# 1. exact ℕ primitives (layer Taska94: PsiWalkFive / PsiLogGrid / PsiAffine)
# --------------------------------------------------------------------------------------
def nsub(a: int, b: int) -> int:
    """Nat.sub — TRUNCATED subtraction.  Callers must know the truncation is intended."""
    return a - b if a >= b else 0

def cdq(x: int, d: int) -> int:
    """ceilQuot x d = (x+d-1)/d   (Taska94:8249).  d > 0."""
    return (x + d - 1) // d

def log2n(n: int) -> int:
    assert n >= 1
    return n.bit_length() - 1

def log_inc_lo(A: int, h: int) -> int:
    """Taska94 PsiWalkFive.logIncLo (D-scale, 10^30)."""
    q = 2 * A + h
    return 2 * D * h // q + 2 * D * h ** 3 // (3 * q ** 3) + 2 * D * h ** 5 // (5 * q ** 5)

def log_inc_hi(A: int, h: int) -> int:
    """Taska94 PsiWalkFive.logIncHi."""
    q = 2 * A + h
    return log_inc_lo(A, h) + 2 * D * h ** 7 // (7 * q ** 5 * (4 * A * (A + h))) + 4

def table_entry(v: int, k: int) -> int:
    """Taska94:3662."""
    return (v >> (128 * k)) & ((1 << 128) - 1)

def raw_bounds(n: int) -> tuple[int, int]:
    """Taska94:3699 rawBounds n = logBucketBounds b (n/2^b) (n%2^b), b = log2 n - 5."""
    b = log2n(n) - 5
    m = n >> b
    t = n - (m << b)
    assert 32 <= m < 64, "log bucket out of range"
    a = m << b
    lo = b * LO_TWO + table_entry(LOG_LOW_TABLE, m - 32) + log_inc_lo(a, t)
    hi = b * HI_TWO + table_entry(LOG_HIGH_TABLE, m - 32) + log_inc_hi(a, t)
    return lo, hi

def base_l(A: int) -> int:
    """Taska94:8250."""
    return FRAC * GRID * raw_bounds(A)[0] // D

def base_u(A: int) -> int:
    """Taska94:8251."""
    return cdq(FRAC * GRID * raw_bounds(A)[1], D)

def slope_l(b: int, span: int) -> int:
    """base.lean W11bAltLine.slopeL: (span << 46) / b."""
    return (span << 46) // b

def slope_u(a: int, span: int) -> int:
    """base.lean W11bAltLine.slopeU: ceilQuot (span << 46) a."""
    return cdq(span << 46, a)

# --------------------------------------------------------------------------------------
# 2. the 562-rough sieve: bins(a, j) = #{n : a+96j < n ≤ a+96(j+1), 562-rough(n)}
#    (this is W11bMicro.bits32 / W11bPairs.sieve, base.lean:18473 / :4403)
# --------------------------------------------------------------------------------------
def primes_upto(n: int) -> list[int]:
    sieve = bytearray([1]) * (n + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(2, n + 1) if sieve[i]]

PRIMES_562 = primes_upto(562)

def rough_bins(a: int) -> list[int]:
    """bins a j for j = 0..32767.  a % 6 == 0 must hold (the sieve's word geometry)."""
    assert a % 6 == 0, "the sieve word starts at a multiple of 6"
    N = SP
    if np is not None:
        ok = np.ones(N + 1, dtype=bool)          # index i <-> a+i, i in [1, N]
        ok[0] = False
        for p in PRIMES_562:
            first = (a // p + 1) * p             # first multiple of p > a
            if first > a + N:
                continue
            ok[first - a::p] = False
        blocks = ok[1:].reshape(32768, 96)
        return [int(x) for x in blocks.sum(axis=1)]
    ok = bytearray([1]) * (N + 1)
    for p in PRIMES_562:
        first = (a // p + 1) * p
        for m in range(first, a + N + 1, p):
            ok[m - a] = 0
    return [sum(ok[96 * j + 1: 96 * (j + 1) + 1]) for j in range(32768)]

def tiny_mass(a: int) -> tuple[int, int]:
    """(count, first moment) of the rough integers of the slot = W30Moment.mass (fastBits a)."""
    bins = rough_bins(a)
    t1 = sum(bins)
    t2 = sum(j * b for j, b in enumerate(bins))
    return t1, t2

# --------------------------------------------------------------------------------------
# 3. the state transition:  W11bMicro.addBounds (base.lean:18543) with m = true
# --------------------------------------------------------------------------------------
def add_bounds(a: int, l: int, h: int, t1: int, t2: int) -> tuple[int, int]:
    x = 4 * base_l(a)                                     # = the `x` of slot
    y = 4 * base_u(a)
    sl = slope_l(a + SP, 96)
    su = slope_u(a, 96)
    l2 = l + (6 * (t1 * x + t2 * sl)) // F
    h2 = h + cdq(6 * (t1 * y + (t2 + t1) * su), F)
    return l2, h2

def row_end(a: int, l: int, h: int, nslots: int = SLOTS_PER_ROW) -> tuple[int, int, int]:
    """(b, u, v) for one make3 record of nslots slots starting at a.

    This is exactly `slots … (fun r => some r) a l h` when every room guard passes;
    the guards are NOT checked here (they need the page handle, see SPEC §2/§4).
    """
    assert a % 6 == 0
    for i in range(nslots):
        t1, t2 = tiny_mass(a)
        l, h = add_bounds(a, l, h, t1, t2)
        a += SP
    return a, l, h

# --------------------------------------------------------------------------------------
# 4. VALIDATION against accepted rows (the whole point of PART A)
# --------------------------------------------------------------------------------------
ACCEPTED = {
    # Task875e5842896d193009aad8d8:16462/16463  (Psi12), rows r0 and r1 (r1 seeds from r0)
    "875e": [
        dict(idx=0, a=100000612368, l=5412646322010325308, h=5412647097144711039,
             u=5423994222908666081, v=5423994998051871874),
        dict(idx=1, a=100201938960, l=5423994222908666081, h=5423994998051871874,
             u=5435343488042178597, v=5435344263194202328),
    ],
    # Task7009fae2c18e45438884b677:16067/16068  (Psi14)
    "Psi14": [
        dict(idx=0, a=500001947664, l=28861290170828437868, h=28861290963280405634,
             u=28873360328736084325, v=28873361121196764163),
        dict(idx=1, a=500203274256, l=28873360328736084325, h=28873361121196764163,
             u=28885430610042293955, v=28885431402511687416),
    ],
}

def validate(which: str = "875e") -> bool:
    allok = True
    for e in ACCEPTED[which]:
        b, u, v = row_end(e["a"], e["l"], e["h"], SLOTS_PER_ROW)
        ok = (b == e["a"] + SLOTS_PER_ROW * SP and u == e["u"] and v == e["v"])
        allok &= ok
        print(f"[{which} r{e['idx']}] a={e['a']} -> b={b} u={'OK' if u == e['u'] else 'FAIL'} "
              f"v={'OK' if v == e['v'] else 'FAIL'}  {'ALL-OK' if ok else 'MISMATCH'}")
    return allok

# --------------------------------------------------------------------------------------
# 5. STUB: constants of a new link  (SPEC §3/§4.2)
# --------------------------------------------------------------------------------------
def make_constants(A0: int, B: int) -> dict:
    """All per-link constants, by the rules read off the accepted files (SPEC §4.2).

    Returns the dict that the emitter needs.  The non-obvious fields (KS, NG, CW, TA,
    TM, TP, HP1/2, HQ1/2, UQ, the plans and the grids) are derived from `pCap4`/`B`
    and the accepted layout rules; `assert` here, refine in the emitter against the
    kernel-side decidable checks (`CfgOK`, `SeedBounds`, `GridOK`, `PlanOK`, §B.9).
    """
    pCap4 = B // 563
    tCap4 = B // 563 ** 2
    qCap4 = B // 563 ** 3
    k0 = int(0)  # placeholder: floor(2^24 * ln A0) - 2, needs exact fixed-point log (SPEC §4.2)
    k1 = int(0)
    return dict(A0=A0, B=B, pCap4=pCap4, tCap4=tCap4, qCap4=qCap4, K0=k0, K1=k1,
                GK=261632, KS=None, NG=None, WN=None)

# --------------------------------------------------------------------------------------
# 6. STUB: emission (SPEC §4.3 - §4.6)
# --------------------------------------------------------------------------------------
def emit_row(a: int, l: int, h: int, u: int, v: int, code: int, n: int, idx: int) -> str:
    """One `make3` record; `code` is the 4n-bit width word (n hex digits), idx the row number."""
    return (f"private noncomputable def r{idx} := make3 (prepC pageLitL) encD true "
            f"0x{code:0{n}x} {n} {a} {l} {h} {u} {v} (by decide)\n")

def emit_tree(items: list[str], comp: str = "Step.comp", down: str = ".down") -> str:
    """Balanced binary `Step.comp` tree over consecutive items (the wk*/walk* shape)."""
    assert items
    level = [f"r{i}{down}" if isinstance(i, int) else i for i in items]
    while len(level) > 1:
        nxt = []
        for i in range(0, len(level) - 1, 2):
            nxt.append(f"({comp} {level[i]} {level[i+1]})")
        if len(level) % 2:
            nxt.append(level[-1])
        level = nxt
    return level[0]

def emit_atom(consts: dict, start_state: tuple[int, int], slot_budget: int) -> str:
    """STUB.  Produces a full atom file.

    Required pieces, in order (see SPEC §4 for the exact emission rules and sizes):
      1  header: 3 Mathlib imports + import of the tier handle module; namespace PsiN
      2  constants block: A0, B, caps, K0/K1, S', PAD, powTop/powBits, SPAN
      3  data block: KS, NG, WN, CW, TA, TM, TP, HP1/2, HQ1/2, UQ, EX, NM, plans, grids
      4  the engine block (verbatim template from Task7009fae2:590-980)
      5  the literal layer: bank parts (BANK - the hard stub), cells, bankT/bankV, slV/slVV,
         cumulative tables, v2_*/prA/prB/prC, secT2/3/4, gs0..gsNG-1
      6  the proof block PART 0b/4 (verbatim template) + the data checks (by decide)
      7  rows: for each block of SLOTS_PER_ROW slots call row_end, emit r<idx>
      8  wk*/walk*/endState/range and the public theorem
    """
    raise NotImplementedError(
        "PART B needs (i) the bank histogram of the 562-rough integers <= pCap4 and its "
        "chunking (WALK-GENERATOR-SPEC §4.4) and (ii) a Lean compile to validate each "
        "literal; only PART A (row states) is reproducible without Lean."
    )

# --------------------------------------------------------------------------------------
# 7. cut/file plan (SPEC §5)
# --------------------------------------------------------------------------------------
ACCEPTED_CEILING_SLOTS = 79552        # largest accepted single file: eceaf, 1243 records
CLOSURE_LIMIT = 16                   # community dependency closure (direct+indirect)

def plan_interval(lo: float, hi: float) -> None:
    width = hi - lo
    slots = width / SP
    files = -(-slots // ACCEPTED_CEILING_SLOTS)      # ceil
    print(f"[{lo:g}, {hi:g}] width={width:.6g} slots={slots:.0f}")
    print(f"  files at <= {ACCEPTED_CEILING_SLOTS} slots: {files:.0f}")
    print(f"  closure check: {files:.0f} modules <= {CLOSURE_LIMIT}? "
          f"{'YES' if files <= CLOSURE_LIMIT else 'NO  -> this task must itself be cut further'}")
    print(f"  max single-task width with closure {CLOSURE_LIMIT}: "
          f"{(CLOSURE_LIMIT - 1) * ACCEPTED_CEILING_SLOTS * SP:.6g}")

if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "validate"
    if cmd == "validate":
        sys.exit(0 if all(validate(k) for k in ("875e", "Psi14")) else 1)
    if cmd == "plan":
        plan_interval(float(sys.argv[2]), float(sys.argv[3]))
    else:
        print(__doc__)
