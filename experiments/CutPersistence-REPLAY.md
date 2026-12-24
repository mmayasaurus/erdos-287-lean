# Persistent prime-power levels and joint future mass
In any exact sum-one list, when a prefix's reduced denominator contains p^e, an intervening block without a multiple of p^e cannot remove that level; the final suffix must supply a selected multiple. Lean checks this at arbitrary cuts, the equal activity of matching cuts across an empty band, and smoothness of the prefix if the suffix is smooth.

For multiple active prime powers q forming a mutually coprime family with pairwise products exceeding the largest future denominator M, no future site can carry two of them. Thus a separate future site is needed per active level. Lean verifies an exact mass lower bound by summing the reciprocals of the maximum allowed carrier sites for each level, and the corresponding prefix mass cap. This improves the individually necessary capacity checks in principle, without assuming the claimed lower bound holds uniformly at every scale.

Two concrete conditional dense prefixes illustrate the improvement: [3,5,6,7] with suffix cap14 has remaining mass11/70, while 5 and7 carry cost ≥6/35, too large; [3,4,5,7] with suffix cap21 has remainder31/420 and combined minimum41/420. In the second example both primes have multiple possible future carriers, and each minimum cost individually fits. These are conditional prefix exclusions, not new overall finite bounds. Other active prime powers may already provide additional obstructions; no claim this is the only possible method.

Experiments: 36 random dense paths tracked exact active levels and lifetimes, many unresolved at endpoint (as expected for random paths, not counterexamples). Scanning 12,744 generated partial lists at small scales found 9,370 lacking a future carrier, 3,374 passing individual and collective tested bounds, no extra joint contradiction on that particular sample. Focused search found the two checked prefix fixtures above.

Lean 4.37.1 standard axioms only. Replay:
```
lake env lean -R . CutPersistence.lean
lake env lean -R . CutLifetimeGraph.lean
lake env lean -R . CutSmoothness.lean
lake env lean -R . CutCapacityFixture.lean
python CutLifetimeExperiment.py
python CutCapacityExperiment.py
python CutArtificialGrid.py
python CutActualMassFixture.py
python CutDensePrefixFixture.py
python CutMultiCarrierFixture.py
```
