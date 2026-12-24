# Joint anchored gap-path DP

This combines the exact compressed prime-state modulus with a path automaton enforcing adjacent-pair coverage, and combines coprime state moduli by their product. The DP stores two sets of residues per suffix (previous site retained or omitted), rather than storing all paths. Its recurrence computes both sets in one pass.

For prefix [5,6,7], tail 8..35, common denominator 144403552893600, levels 7 and 17: each individual residue target has support in the gap path, but the joint residue target 85 modulo 119 does not. Both the necessary constraints and the conditional exclusion are checked in Lean. There are 24 joint residues, compared with 7 and 4 single-state residues, so the two sets are not independent. This is an example inside the verified finite range and may be excluded by other tests. No W203 extension or novelty claim.

The exact Python search finds five separate joint failures in 56 sampled prefixes when each prime level has at least two future carrier sites. It is an exploratory computation, not proof of all five. The proof checks the fixture independently using kernel evaluation.

Triple experiment: prefix [5,6], future range 7..31, common denominator 72201776446800. Every pair among moduli 7,11,13 individually passes the anchored gap path screen, but product modulus1001 excludes the target. Exact search found two distinct three-row examples (one repeated) over 2440 trials and 2616 pair-compatible triples. The proof uses the full common denominator identity and a generic divisor of the common denominator.

AnchorGapBits implements the same two boundary states with circular bit shifts, instead of explicit residue lists. Lean checks completeness and the generic product obstruction, as well as the 1001-modulus triple fixture's bitset. All 12 printed theorems in these two files compile in Lean 4.37.1 with only standard axioms. Compile after CutStateModulus.
