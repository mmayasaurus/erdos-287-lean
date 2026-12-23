# W109: tighter harmonic window, same previously certified primes

The old W108 cutoff was floor(105922*2^10835/100000).
The new exact cutoff is 135913*floor(2701*omaMaxTightP/50000),
approximately 4.8420708195414470783 × 10^3261, 1.000096587543986
times W108. This uses the same terminal OMA pair found by @sloan111
(credit: https://github.com/lefttosolve2/open-math-agents/pull/333331).
It is a tighter harmonic inequality only, not a newly located pair.

The kernel verifies the upper sum
sum_{j=50000}^{135912}(floor(10^14/j)+1)=99999829136433<10^14.
Then all four new modules have checked against the existing compiled
W108/OMA10309 dependency checkpoint in Lean 4.37.1; the final theorem
gap_at_least_three_oma_max_tight uses only the three standard axioms.
No independent clean rebuild has been performed; this is not a
solution of the full conjecture.

The independent Proth pair search is a prospective new frontier search.
The separate reuse scan of the final eight source certificate rows
tested 169 candidate combinations including 167 fresh prime candidates,
none successful; a previously present pair enabled the tighter endpoint.
