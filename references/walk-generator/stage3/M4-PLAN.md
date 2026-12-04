# M4b plan design for the tier (hand-checked constraints, 2026-12-05)

Constants: `CW = 26,563,699`, `TA = 4·CW = 106,254,796`, `KS = 17·CW = 451,582,883`,
`WN = 12,296,720`, `TT = tg tCap4 + 2 = 251,228,999`, `TQ = tg qCap4 + 2 = 144,971,967`,
`EX = 12`, `NM = 65,600,000` (`<= 2^26`, and `>= 2·CW + WN = 65,452,118`).

## Cuts (forced by `CfgOK` unless noted)

| constant | value | why |
|---|---|---|
| `TM` | `9·CW = 239,073,291` | `w2: KS+WN <= 2·TM` forces `TM >= 231,939,802`; cell boundary + in `gridB` |
| `TP` | `7·CW = 185,945,893` | `w3` forces `>= 178,812,404`; `sAA..sCC` force `TP-TA <= 100,663,296`; the only cell boundary in `[178.8M, 206.8M]` |
| `HP1, HP2` | `5·CW`, `6·CW` | thirds of `[TA, TP]` = cells 4, 5, 6 |
| `UQ` | `10·CW = 265,636,990` | `u4: UQ >= 251,370,011`; cell boundary + in `gridQ2` |
| `HQ1, HQ2` | `TA + (TQ-TA)/3` ~= `119,160,519`, `TA + 2(TQ-TA)/3` ~= `132,066,243` | thirds of `[TA, TQ)` |
| `TT`, `TQ` | as above | data constants |

## Plans (each entry `(u, v, a, b)`; `o = KS - (u+a) = CW`)

* `pl2` (5 entries; `tile [TA, TM)`, right slices `[12CW, 13CW+WN)`, `[11CW, 12CW+WN)`, ...,
  `[8CW, 9CW+WN)`): for `j = 4..8`: `(j·CW, (j+1)·CW, (16-j)·CW, (16-j)·CW + CW + WN)`.
  `u+a = 16·CW`, `b+u = 17·CW + WN = KS+WN` (coverage equality), piece+slice = `2CW+WN <= NM`.
* `pl3a` (3 entries; `[TA, TP)`): for `j = 4..6`: `(j·CW, (j+1)·CW, (12-j)·CW, (12-j)·CW+CW+WN)`.
* `pl3b` (3 entries; `[TP, TT)`): `(7CW,8CW,9CW,9CW+CW+WN)`, `(8CW,9CW,8CW,8CW+CW+WN)`,
  `(9CW, TT, 7CW, 7CW+CW+WN)` (last piece width `TT-9CW = 12,155,708`).
* `pl4` (2 entries; `[2TA, UQ)`): `(8CW,9CW,8CW,8CW+CW+WN)`, `(9CW,10CW,7CW,7CW+CW+WN)`.
* `gridB` = `[4,5,6,7,8,9,10,11,12]·CW` (+ `TT` if needed as a plan cut end); `gridQ` = the
  right-slice starts `{9,8,7}·CW` plus the `pl3a` starts; `gridQ2` = `{7,8,9,10}·CW`.
* `PlanOK` checks (per entry): `a+u = 16CW <= KS+1`; `b+u = KS+WN` (coverage);
  `(v-u)+(b-a) <= NM`; `KS <= u+a+33554424 = 458.48M`; `u+a <= KS+WN`.
  `GridOK`: consecutive cuts are `<= 33,554,424` apart (one `CW` = 26.5M) ✓.
* sections: `secOff s = 8·GK·s`; the walk reads section 5 (groups 45, 46), pages 1466..1486.

## Row / Holds skeleton

50 records (`rows_smalltier.json`), record `i` starts at `a = A0 + 64i·SP`, holds `(l, h)`, ends
`(u, v)`; the width code of a row is 4 hex digits per slot (`pickW code i = 5 + digit i`) and is
chosen in M4c once the page lanes are known.  The proof skeleton is the accepted one:
`recordCheck3`, `slots`, `wk*`, `walk*`, `endState4`, `range4` with 50 rows.

## Certificate check

The prototype proved one entry of the real size (CW x (CW+WN)) passes (`certOK`, 49 s).
A density analog of the accepted `pl2` entry 5 (2M-digit subslices of the same tag regions)
gives a product max digit of **10** — far inside `2^EX = 4096`.  A left slice with ~2.2e3 atoms
against a dense right slice did fail in the first prototype (`m4prod = 0`), so every entry's
`(v-u)+(b-a)` and the actual digit bound must be checked on the final slices (full multiplication
of the 5+3+3+2 = 13 entries, ~5 min each in Python — the plan is for the M4c-side Lean kernel to
do the real check; the Python check is a pre-filter).
