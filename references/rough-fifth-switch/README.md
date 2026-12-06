# Rough-fifth product-switch tasks: reductions and quantified gaps (2026-12-06)

Two open dynamic tasks (`L-goldbach-blue-rough-fifth-{small,balanced}-product-switch`, 173 pts
each) were attacked locally. Both are **not provable from the verified tree**; each reduces to a
missing sharp sieve constant, and both reductions compile (EXIT=0, standard axioms, no sorry).

## small-product-switch
Frozen statement asks for a **coefficient-1 average two-prime-pair upper bound** (`count ≤ W + ε|C|`).
The three dependency modules (`RoughFifthMass`, `RoughFifthSquareError`, `RoughFifthBridge`) only
constrain `C`, never `B`/`W`; the closest constants in the verified tree are 8 (classical upper
sieve), 3.928 (Halberstam), 5.66 (accepted shifted-pair cut). Numerics to `N = 1e10`: `count/W ≈ 1`,
`W/|C| ≈ 1e-3`, so a fixed multiplier `K > 1` covers only `ε ≥ (K−1)·1e-3`. The route's actual
need (`Cut3ecc9e2b` h₁) is `≤ |C|/20`, which the classical multiplier 8 already gives — the frozen
statement is **stronger than the route needs** and is effectively challenge-only.

## balanced-product-switch
Numerics to `N = 1e8` show the frozen statement true with a stable trend. The reduction
(`BlueRoughFifthBalancedProductSwitch.reduction.lean`) machine-verifies L0–L4 and L6:

* L1 each term ≤ 1 ⇒ `switchSum ≤ #B`;
* L2 exact decomposition `switchSum = #primeTriples − modelSum`;
* L3 prime residues ⇒ coprime to the primorial ⇒ `#primeTriples ≤ #siftedTriples`;
* L4 residue invertibility ⇒ different triples give different `p` ⇒ `#primeTriples ≤ |C|`;
* L5 **missing**: a sharp 1D linear-sieve upper bound (`#siftedTriples ≤ modelSum + ε|C|`) with a
  limit constant like Bordignon–Johnston–Starichkova (arXiv:2207.09452v6, Thm 6/51), where the paper
  itself uses a multiplier ≥ 8;
* L6 L5 ⇒ frozen statement (machine-verified).

Conclusion: the switch legs are load-bearing research pieces, not bookkeeping; a proof needs a new
sharp sieve-limit constant (or a weaker frozen statement at the route's actual 1/20 threshold).
