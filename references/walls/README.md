# The four walls, and which one is a policy switch

Read [`WALLS.md`](WALLS.md) first: it takes each remaining family on the desk, names the single
component that binds, and gives the arithmetic. [`AP-ANALYSIS.md`](AP-ANALYSIS.md) is the detailed
AP-ψ chain (constant evaluation, per-task tables, self-build cost). [`CUT-CHANNEL.md`](CUT-CHANNEL.md)
is the actionable part.

Summary:

| family | binding component | shortfall |
|---|---|---|
| plain ψ intervals `≥ 10¹²` | `KERNEL_VERIFY_SECONDS = 1200` vs slot count (`deploy/jenkins/verify_proof.py`) | **8.6×** narrowest, 27–36× others |
| AP-ψ explicit constants | explicit constant in the explicit formula | **544×** with the theoretical floor `C > 2`; **2.83·10¹³×** with the evaluated `C`; **11–19×** with the best verified GRH input |
| GRH-premised `exceptions` (2 tasks) | task implies strong Goldbach once GRH is a theorem | — |
| Farey deep sieve `U = 3` | `β₂ = 4.266450 > s = 3`, so `f₂(3) = 0` | empty interval |

Two facts worth carrying:

* **The 2 MiB byte limit is not what blocks the interval family.** `make3`'s slot parameter is
  unbounded, so the narrowest open target compresses to 1.8–1.9 MB. What blocks it is the 20-minute
  kernel window against 687,398 slots, versus a largest-ever accepted single file of 79,552 slots.
* **The cut channel is globally closed** (all 1,244 claimable tasks: `takes_cuts=false`,
  `cut_reason=cuts_closed`), and the `[10¹¹,10¹²]` wave was *only* possible because it was split
  into premise tasks. So the wall above `10¹²` is a policy switch, not a mathematical obstacle.

Everything below `10¹²` in this band is already proved; everything above it is budget-blocked rather
than open.
