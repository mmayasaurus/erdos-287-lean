# W110: new independently searched Proth pair
The exact endpoint is w110U = 13590*floor(w110N/5000), about
1.1793238140301279307 × 10^3262, 2.435577375842289 times W109.
The new pair is from seed 14 of proth_hub_search.py, a hub optimization
inspired by @sloan111's OMA primorial wheel. The earlier continuous
prefix remains credited to @sloan111 and prior contributors.
The raw certificate is proth_hub_hit.json. Both modular half-order
witnesses, exact cofactors, adjacency, budget and overlap independently
checked with GMP and then in Lean 4.37.1. W110.lean imports the W109
checkpoint and gives the unconditional continuous finite theorem
gap_at_least_three_w110, standard axioms only. The full conjecture
remains open; there has been no new outside clean replay.
