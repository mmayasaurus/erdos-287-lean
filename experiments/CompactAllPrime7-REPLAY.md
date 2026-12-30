# Extending finite-prime near-one coverage to 7 and 11
Check (in order) CompactLowerMenu, CompactSmoothSeven, CompactLowerSmallMenus, CompactLowerSites, CompactLowerRepair, CompactLowerMass, CompactLowerStart, CompactLowerNearOne, CompactLowerAligned, CompactLowerUnconditional, CompactAllPrime7. Lean 4.37.1; staged on the W1317 checked dependencies.

For primes 7 and 11 the top menus are {2,4,6} and {4,6,8,10}. Their inverse subset sums exhaust the prime fields. Scaling by a 5-smooth multiplier between 3/4 and 1 times the layer scale preserves the residue menu. The wider .21–.94 cofactor band and revised aligned endpoints B=125*2^(d−7) fit the original gap geometry. The earlier descending largest-prime construction applies to the remaining primes >=13.

The theorem every_prime_from_7: for any finite H and error parameter N, there is B>N and a gap-safe set inside [ceil(B/5),B] whose prime-power divisibility tests for every prime 7<=p<=H pass at full precision, with reciprocal mass within 1/(N+1) of one. This neither clears all primes up to B nor guarantees equality to 1. The final theorem depends on only propext, Classical.choice, Quot.sound.
