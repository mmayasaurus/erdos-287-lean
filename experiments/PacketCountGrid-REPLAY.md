# Identical-packet count lattice (W203 supplemental)
The five generic statements in PacketCountGrid.lean were checked in Lean 4.37.1, with the standard axioms only. For rational packet contributions each either 0 or 1/D, write their sum k/D. If the reduced denominator of the complement divides B and the total is 1, then D/gcd(D,B) divides k. Thus any certified count interval disjoint from this lattice excludes the solution. This does not establish that the needed count interval occurs in every denominator range.

The computational tests are exact but not in themselves Lean theorems. The strong graph scan (PacketCountGraph.py) tried 1,904 small intervals; known empty rows or required endpoints already excluded all. The relaxed scan (PacketCountGraphRelaxed.py) omitted empty rows and endpoint constraints so the incremental effect of vertex-cover clauses among binary packets could be isolated: 2,889 interval tests, 436 already eliminated by zero-adjacency, 1,866 without a remaining packet edge, 233 with an existing modular obstruction and 354 passing. None gained a new modular obstruction from the graph constraints. The largest passing graph component had four vertices. PacketCountLattice.py found 354 duplicate unit-mass groups across sampled intervals, but all had unit lattice spacing after including other available denominations. This is a negative test of this particular relaxation, not a proof of the conjecture or a statement about all scales. Existing W203 finite bound unchanged.

Replay using the repository's pinned Lean 4.37.1 project and imported modules:
```
lake env lean -R . PacketCountGrid.lean
python PacketCountGraph.py 100 1601 17
python PacketCountGraphRelaxed.py 100 2401 17
python PacketCountLattice.py
```
