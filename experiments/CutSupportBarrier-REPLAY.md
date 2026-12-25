# Exact limitation of Boolean prime-power lifetime checks

Lean 4.37.1. Standard axioms only. Build CutSupportBarrier after CutLifetimeBudget and CoverLCM.

For a selected list S and cut i, define D_i = gcd(lcm(S.take i),lcm(S.drop i)). A prime power q divides D_i iff both sides contain a q-carrier. At a crossing d, d divides lcm(D_before,D_after) iff each prime-power level dividing d has a carrier elsewhere in the list. This equivalence is verified in Lean with no fixed-depth limit. Thus choosing the artificial maximal grid simultaneously satisfies every such jump constraint whenever all occurring levels have redundant carriers. Nesting and persistence hold by definition. These are not genuine rational prefix denominators; the missing information is the numerator.

The 42-site fixture in [26,80] passes each jump condition but has a real prefix off its artificial grid at cut 27. Its mass is not one. The 133-site fixture in [61,255] passes every jump condition as well, is ordered with gaps <=2, and has exact mass strictly between 1 and 1+10^-6. CutSupportSearch.py is exploratory and produced the latter list; the concrete theorem, not the search, certifies its properties.

For N>=2 carriers, (N-1)*ceil(q/2)>=ceil(N/2)*ceil(q/2). This means the natural first/last-carrier-span upper bound always accommodates the previous lifetime lower bound; summing the inequality over primes cannot yield a contradiction on its own. Exact numerator interactions are therefore necessary.

A separate literature-derived limitation: by harmonic-subset entropy log F(M)=o(M) (see Bettin, Grenié, Molteni, Sanna https://arxiv.org/abs/2509.10030 and references), omissions chosen from a fixed parity at fixed positive density give exponentially many gap-valid lists of identical endpoints, cardinality, exact reciprocal mass and any fixed finite list of bounded-degree integer moments at some rational value. Pigeonholing gives no reason for that value to be one. This asymptotic observation is classical reasoning using the literature, not a Lean theorem in this file.

No full conjecture resolution follows.
