# Mixed parity, simultaneous ordinary-prime repair
Staged Lean 4.37.1 verification with existing checked dependencies. Order:
RestrictedBackboneTargets, ActualOddBackboneTargets, MixedOddRepairFixture, ParityForcedRow, ActualParityForcedAnchors, DyadicInteriorAvailability.
All printed axioms are propext, Classical.choice, Quot.sound.
- Generalizes disjoint reserve selection to only require zero cross-row contributions on sites actually available for repair, and retains an existing divisibility invariant.
- At sufficiently large dyadic scales, odd cofactor reserves of high ordinary primes clear all those rows jointly under explicit height/blocking budgets, preserving full dyadic divisibility and the gap rule. Does not assert those budgets always hold or exact sum one.
- Exact [20,100] fixture: add 33,55,77,95 to the previously binary-cleared mixed-parity mask; the result clears 2^6*11*19.
- A nonempty prime row with both parity-only cofactor sums too small must use both parities. In [57,114], endpoint 57 forces all four carriers 57,76,95,114 by the p=19 row. This is a conditional consequence, not an actual sum-one list.
- In a span longer than half the upper endpoint, all dyadic layers at least two below the highest have available interior carriers. This does not guarantee viability in the presence of forbidden neighbors.
These structural results are not new continuous coverage or a solution to the infinite conjecture.
