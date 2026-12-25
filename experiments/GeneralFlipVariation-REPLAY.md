# Arbitrary degree sign-separation obstruction
Lean 4.37.1 verifies `no_separated_signs` and `no_aligned_polynomial` using only standard axioms. For positive rational positions x and signed weights w, vanishing moments of orders 0 through k-1 and vanishing reciprocal flip mass sum w/[x(x+1)] exclude any strictly sign-aligned product of at most k factors (r-x), r positive. Reverse the weights if needed.

Proof: for P=product(r-X), A=P(0)>0 and B=P(-1)>=A. Q=((B-A)X+B)P has equal evaluations AB at 0 and -1; thus Q-AB is divisible by X(X+1), with quotient of degree <k. Its weighted sum vanishes by the moments. The rational function Q/[x(x+1)] must have zero weighted sum, yet every summand is nonnegative and at least one is positive under the sign alignment hypothesis.

This is a general algebraic certificate, extending the fixed cubic case; construction of the separators from arbitrary ordered sign runs is not formalized here. It applies to structured competing repairs with fixed moments and mass, not automatically to every gap-two counterexample. It does not establish the conjecture or change the numerical range by itself.
