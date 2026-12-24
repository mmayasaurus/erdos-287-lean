# Saturated gap-edge cardinality and a mass threshold
The five-packet fixture now forces 49 sites including endpoints 196 and 587, with 158 disjoint gap edges avoiding those sites. Exact cardinality is therefore ≥207. If equality held, each covered edge would have exactly one selected member and no unmatched site could occur. Then 267 is absent; the successive gap and saturated-edge implications force 266,264,262,260,258,256. But 256 is forbidden after excluding the unique maximal 2-power 512. Lean proves the resulting lower bound 208 and arbitrary-length alternating-chain/saturation lemmas. Thus the computational minimum of 208 from the preceding relaxed cardinality test has a direct Lean proof under endpoint membership. A generic threshold inequality for total mass vs cardinality also verifies a **stronger** minimum of 348 for the full sum-one hypotheses using 18 forbidden sites and threshold 1/559. The weaker 208 result still illustrates a different combinatorial implication, not a superior full-instance bound.

The computational comparison confirms the ordinary mass-only lower bound without omissions is 336; the 18 omissions improve it to 348. Activating five packets or the 49 forced sites did not improve 348 in the mass-only relaxation. A scan of 514 intervals using the saturation test finds 120 direct conflicts, 394 noncontradictory saturations; no further saturation contradictions in this sampled range. All these finite examples are inside W203, which is unchanged.

Lean 4.37.1, only standard axioms:
```
python PacketFiveCardStrongGenerate.py
lake env lean -R . PacketFiveCardStrong.lean
lake env lean -R . PacketCardSaturation.lean
lake env lean -R . PacketAlternatingChain.lean
lake env lean -R . PacketCardThresholdMass.lean
python PacketCardModTest.py
python PacketCardSaturationScan.py
```

Follow-up: dual count-mass threshold inequality verifies the upper bound 364 from the same 18 omitted sites, using threshold 1/206. Thus under the full fixture hypotheses the total count must lie in [348,364], exactly 17 possible integers. These bounds use a mass relaxation; the result neither asserts all 17 counts are feasible nor advances the overall cutoff.
