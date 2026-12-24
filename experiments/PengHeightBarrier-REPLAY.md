# A height barrier in Peng's label construction

Source: Xuyang Peng, Denominator gaps in Egyptian fractions: a finite reduction for Erdős Problem #287, Lemma 2.2(i) and Lemma 2.3, https://hexagonmath.org/pdf/2612.00039v1 .

Peng requires every pair of positive distinct labels a<b to satisfy b-a | a. The divisibility forces their 2-adic valuations to be distinct: equal levels would make b-a divisible by the next power of 2, contradicting divisibility of a. A k-label set satisfying this condition therefore has maximal label H≥2^(k-1). Lean verifies this for all k. It is an intrinsic lower bound on the label height in this template, not a lower bound on the true conjecture's cutoff and not a claim that this elementary observation is new to mathematics.

The adjacent-multiple identity in Lemma 2.3 uses only the two selected labels' difference divisibility. A sparse cross-group edge condition need only color adjacent vertices by distinct valuations, not force distinct valuations across all k labels. For example labels (30,34) and (35,36) form two groups with all cross edges satisfying the divisibility; 30 and 34 have the same valuation. Lean checks this exact witness and the pairwise identity. Future work needs to retain all the other requirements: appropriate normalized distances, control of H and D=lcm(labels), admissible slopes, and effective sieve moment estimates. No improved analytic cutoff follows from this witness.

The exact small clique experiment gives minimal maximal label 2,4,12,48,240 for sizes 2 through 6 (computational only; no large extrapolation).

Replay using Lean 4.37.1: lake env lean -R . PengHeightBarrier.lean; python PengHeightExperiment.py; python PengSparseWitness.py.

Follow-up: both groups can repeat levels simultaneously: [63,65] and [66,70], all cross pairs obey the difference rule and all labels divide 90090. Checked in Lean; found by PengGroupSparseSearch.py (search cap 600, no 3-by-3 all-repeated example in that scan). This remains a tiny geometry witness without the sieve-distance constraints.
