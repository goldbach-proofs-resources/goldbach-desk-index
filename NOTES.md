# NOTES — what was measured, and what will bite you

All numbers below were produced on 2026-12-03 between 03:06Z and 03:30Z from a
clean checkout, using only the public endpoints. Anything not re-run is marked
as such. Reproduce with the commands in `README.md`.

## 1. Statement hashes: raw bytes, no normalisation

Over `research/gaps.json` on `main` (blob `d0020fde`, 1,261 gaps):

| candidate normalisation | reproduced |
| --- | --- |
| `sha256(statement)` — bytes as they appear, newlines and indentation included | **1261 / 1261** |
| whitespace collapsed to single spaces, then hashed | 1085 / 1261 |
| all whitespace removed | far fewer |

The 176 that the collapsed form misses are exactly the multi-line statements,
the `by \n classical \n exact \n let ...` ones. With the raw form the mismatch
set is empty, on a catalogue built from a later revision than the file.

Child ids behave the same way:

```
L-goldbach-cut-<k>,  k = sha256("goldbach\n" + statement)[:24]
```

Checked against a frozen snapshot of the desk's own `read_task` output:
**518 / 518** hash-shaped ids reproduce. The 8 that do not are named gaps
(`L-goldbach-li-liu-*`) whose ids were never hash-derived.

Consequence: `catalogue ⊣⊢ cut modules` is a join you can do offline, so
`proved` becomes diffable.

## 2. `depends_on` is not a premise set — the 15-task trap

`research/gaps.json` carries a `depends_on` list on 788 entries. Of the 1,261
entries, **15 have every `depends_on` id already `proved`** and are themselves
still open. It is very tempting to read that as "closable by assembly, no new
mathematics". It is not:

- `depends_on` is a *reference* relation ("this result is about, or would feed,
  that one"), not the premise set of a cut.
- Those 15 are almost all red-team targets — `red-team-a-hecke-moment-shadow`,
  `red-team-b-linnik-five-shift-profile`, `red-team-b-hecke-signed-residual`,
  `liouville-red2-missed-target` — i.e. problems written *to break* the results
  they name. Their dependencies being proved is the setup, not the solution.

A cut-based closure check has to go through the cut modules
(`lean/Conjectures/Cuts/Cut*.lean`, two shapes: `(h1 : P1) (h2 : P2) : S` or
`: (P1 → P2 → S)`), not through `depends_on`.

## 3. Endpoints, as of 2026-12-03T03:16Z

| host | state |
| --- | --- |
| `https://www.goldbach.tech` | 200, 0.22 s — serves the desk API and `verified-imports.json` |
| `https://www.movan.tech/goldbach` | 200 — same machine (`47.108.30.3`), same payloads |
| `goldbach.tech` (apex) | **no A record** from the resolver in use (`100.100.100.100` answers with SOA only). Tooling that strips `www.` fails on this host, not on the API |
| `jenkins-hook.goldbach.tech` | resolves (`114.55.113.128`) but **TCP/443 connect times out** (10 s, repeated). This is the host the per-gap brief still points at for `verified-imports.json`; `https://www.goldbach.tech/verified-imports.json` serves the same file |

The whitelist is not static: 6,538 → 6,541 → 6,545 modules within ~15 minutes
while this was being measured. Refresh at use time; do not trust a cached copy
to answer "is module X importable yet".

Pool at 03:30Z: 1,288 claimable, 601 with `active_claims == 0`, 1 with
`pending_verifications`. Catalogue: 4,971 entries — 2,522 `proved`, 2,623
`resolved`, 96 `refuted`, 1,944 `claims_closed`. Note `resolved` and `proved`
are different flags, and `refuted` is a real outcome: 96 entries on the board
are closed by proving the negation, which is a legitimate and often much
cheaper route than proving the statement.

## 4. Vacuous statements do ship to `main`

Two published cut modules are true only because two hypotheses cannot hold
together:

- `Conjectures.Cuts.Taska7ba4f6e0674ca12367e6c03`:
  `∀ x1 ≤ 99999999999999, 10^14 ≤ x1 → x1 ≤ 10^19 → |ψ x1 - x1| ≤ 0.94 * √x1`
  (`x1 ≤ 1e14 - 1` and `1e14 ≤ x1` are incompatible)
- `Conjectures.Cuts.Taska2a3996146c0b326af14abb0`: `x1 ≤ 0` together with `10^12 < x1`

They cannot be used as bridges for the corresponding open interval tasks, which
carry the same bounds minus the contradictory one — a proof that cites them will
not typecheck against the open statement. Reported independently in
[discussion #7603](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7603).

A naive scanner for this shape is easy to write and easy to get wrong: matching
`a ≤ x` and `x ≤ b` anywhere in a declaration produces over a thousand false
positives on 4,095 cut modules, because the bounds live in different branches
and under different binders. Nothing in this repository ships such a scanner;
the two ids above are the concrete anchor if you want to write one properly.

## 5. What is *not* verified here

- The 96 `refuted` flags are taken from the catalogue; none was re-derived.
- No statement in this repository was compiled or kernel-checked. This is an
  index of what the desk says, not a verification of it.
- The endpoint table is a snapshot of one network path at one time; a host that
  timed out for the author may be fine for you.
