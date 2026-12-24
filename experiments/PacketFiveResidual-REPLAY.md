# Five activated packets and exact residual mass
The 73-row example has been extended to five disjoint large-prime row packets. For a hypothetical positive small-gap sum-one list confined to [196,587] meeting a denominator ≥512, Lean verifies every member of a fixed 16-site list must occur. Its reciprocal mass is exactly 1/24, so the filter complement must sum to exactly 23/24. This proves the residual statement under the stated range and crossing hypotheses, not existence of a hypothetical list. A general sorted forced-subset residual lemma is provided. The interval is already covered by W203.

Exact computational follow-up (not Lean-certified): forcing the five rows and immediate neighbors gives 47 mandatory sites, 18 omitted. 92 individually feasible prime power modulus tests and 2812 feasible-individual modulus pairs (product ≤100000) give 34 pair failures but no extra pair failure attributable to the forced packets. The count-layer path on 17 feasible prime-power modules ≤60 base prime gives allowable total sizes 204–370 before adding five packets, 208–370 after (all sizes in the respective intervals), excluding four cardinalities. These are necessary constraints and not new overall exclusions. Gap-only mass bounds shift lower limit about .56477→.57943, still below one; upper stays about 1.04654. Scan of 668 small intervals gives 148 direct conflicts and 520 tested with largest extra forced packet mass 22367/1402695 in [225,621]. Existing ordinary singleton propagation alone also produces an adjacent-omission contradiction in the [196,587] example. No new frontier advancement.

Replay (Lean 4.37.1 pinned project):
```
python PacketFiveResidualGenerate.py
lake env lean -R . PacketFiveResidual.lean
lake env lean -R . PacketFiveResidualExact.lean
lake env lean -R . PacketResidualGeneral.lean
python PacketResidualControls.py
python PacketResidualForcedCount.py
python PacketResidualMajorant.py
python PacketFiveMassScan.py
```

PacketFiveCardinality.lean adds a reusable disjoint-edge counting theorem and a Lean-checked lower bound 202 on the total count when both endpoints 196 and 587 are actually selected. This is deliberately weaker than the separate computational count-layer result, which has not been Lean-verified.
