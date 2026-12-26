# Quantitative short-prime-interval transfer (December 25, 2026)

Checked in Lean 4.37.1 using the existing dependency chain, with the three standard axioms only:
- QuantitativePhaseBlocks: an injective disjoint witness count charges H distinct exceptional starting points to each bad block of either kind. Good blocks force distinct unit edges.
- QuantitativePrimePhase: for an actual counterexample spanning a grid of K blocks of length 4H in the upper band, if E contains all prime-free starting points of length H in the specified range, then K H <= J H + 2 |E|, where J counts unit edges.
- PrimePhaseMass: automatically derives the band start condition from the endpoint bound; combines the previous theorem with the exact rational reciprocal-mass bound. The harmonic baseline from a+1 through M, plus K/M, is at most 2 + 2|E|/(HM).

Analytic context (not formalized here): Jia, *Almost all short intervals containing prime numbers* (1996), https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf, gives almost-all prime presence for lengths at scale X^(1/20+epsilon). With H growing like M^theta, theta>1/20, H=o(M), A near 3M/4 and K near M/(32H), the analytic o(M) exceptional estimate would yield Omega(M/H) forced unit edges and a mass correction of order 1/H. This is a proposed application of the published analytic result, not a Lean proof of that result. Runbo Li's later preprint https://arxiv.org/abs/2407.05651 claims a stronger exponent; it is not assumed in the Lean theorem.
The proofs do not claim independent adjacent switches or prime-row alignment, and do not settle the full conjecture.
