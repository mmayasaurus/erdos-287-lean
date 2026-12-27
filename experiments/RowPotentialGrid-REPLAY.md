# Row count potentials, high prime-power exchange invariance, and band entropy
Staged Lean 4.37.1 checks: RowPotentialGrid, RowPotentialGapWord, RowPotentialFixture, UpperPowerNeutral, RowEntropyProduct. Each corresponding check log reports only standard axioms. No independent replay is claimed.

Subtract a row-dependent potential from each reciprocal weight. If each feasible slide has adjusted gain divisible by G, any chain of feasible moves has endpoint adjusted gain divisible by G. For fixed gap words, the general transfer follows from permutation of steps and adjacent swaps. An arithmetic fixture from interval [5,23] uses the four displacements (6,7), (8,9), (10,11), (21,22); labeling the third by its row-5 count change makes the adjusted gcd 965770 rather than 193154. This is a fivefold arithmetic refinement, not a strict full target exclusion: the old modulus already rejects the target. The potential principle applies at any finite size.

In a row with cofactors at most H, a prime power exceeding H/2 has at most one carrier. Any exact neutral signed exchange must leave that carrier fixed. For modular-neutral signed changes supported on k distinct cofactors, changing a carrier requires p <= k H^(k-1), by the existing sparse numerator bound. This extends the earlier harmonic triple dyadic invariance to arbitrary exact signed exchanges and arbitrary prime-power factors. It does not show all global neutral exchanges split into exact neutral rows.

The band-row entropy theorem bounds the number of distinct reciprocal sums by the product of the actual smaller cofactor-pool counts times a common-grid bound for the smooth part. Scaling a pool by a positive integer preserves its number of distinct sums. This formalizes a finite recurrence with endpoint-sensitive pools; the asymptotic band entropy estimate needed to improve Chen's threshold is not established.

All statements are partial results; the full conjecture remains open.
