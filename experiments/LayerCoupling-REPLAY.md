# Coupling prime-power layers

For span [7,19], selection bits x_d must obey the gap condition and
necessary congruences 16 sum(x_d/d)=0 mod 4 and 9 sum(x_d/d)=0 mod 9
(using the inverses of denominators after p-part removal).
The nonzero coefficients are 2*x8+x16 and
x9+3*x12+6*x15+5*x18. Lean proves these conditions jointly
inconsistent even though either two-digit condition with the other's
first digit is satisfiable. The full independent witnesses satisfy
the gap rule; the script enumerates all 233 lists and finds 13 and 6
separate candidates respectively, but none jointly.
Translation by 5184=64*81 preserves normalized coefficients because
the cofactor modulo p^2 and the exact valuation are preserved.
The quotient residue identity is Lean-checked; the periodicity
application is a paper argument plus exact checks at four translations.
No frontier improvement: translated short spans do not have enough mass.
A small-interval survey saw 17 joint contradictions out of 529
intervals where both separate tests were satisfiable (1276 tested).
A separate survey of 1500 wider intervals (a/b in {.14,.2,.25,.3,.35},
b at scales 100,1000,10000) found no new joint contradiction when both
separate tests passed. Thus the small examples establish genuine
coupling but the first two 2/3 layers alone do not appear strong
enough at larger admissible widths. No assumption of random residues.
