# W111–W112: two more independent certified pairs by reusing a prime hub

Using a prime already proved in W110, the common-coefficient neighbor
search found a new partner (cofactors 2406,2407). This gave W111
up to 1.6021756615225792215 × 10^3262. Feeding this pair back to
the same search yielded W112 (cofactors 2647,2648) reaching
1.7619272854384159532 × 10^3262, about 1.494 times W110.
Both exact endpoints are 13590*floor(wXN/5000).

Both pairs passed independent exact modular half-order checks,
both LCM coefficient budgets, overlap with prior coverage, and
Lean 4.37.1. W111.lean imports W110, W112.lean imports W111;
gap_at_least_three_w112 is the final continuous finite theorem,
standard axioms only, using existing compiled dependencies.
The prefix through W108 incorporates @sloan111's OMA certificate,
and the wheel idea is inspired by their primorial construction.
These are newly located partners, not merely tighter endpoints.
The full conjecture is still open.

HubDivisorLemma.lean verifies coprimality of adjacent cofactors
and uniqueness of a prime divisor larger than sqrt(N) of any fixed
shifted integer N. Thus distinct cofactor choices of a fixed
shift cannot count as multiple independent prime opportunities.
The effective search tests genuinely different shifted integers.
