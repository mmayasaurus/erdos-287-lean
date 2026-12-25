# Disjoint row quotas and adjacent pair costs
Lean 4.37.1, standard axioms. At least r selected sites in a row R
requires at least r-|R\E| selected sites in the designated early positions E.
Charge the latter using any uniform lower bound c on their increments.
Disjoint rows' charges add without double counting. For a covered pair
(d,d+1), selection at d adds at least 1/(d(d+1)) to the baseline
1/(d+1). The generic baseline lemma combines such charges when the
baseline-plus-increment inequality is available. For a disjoint adjacent
pairing the independent pair inequality can be summed; singleton
contributions require separate accounting. The exact Python endpoint
scan through b=1499 found no new mass contradiction using elementary
height-derived quotas. No new whole-interval claim.
