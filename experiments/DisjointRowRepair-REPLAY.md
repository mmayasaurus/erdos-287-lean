# Disjoint-row repair barrier

For p,q > sqrt(M), distinct prime divisibility rows inside [m,M] are
disjoint. If every row has a locally solvable reserve-set condition,
the union of the row repairs solves every condition while retaining
a backbone whose consecutive gaps never exceed 2. The theorem
simultaneous_prime_repair formalizes exactly this implication.

For fixed m/M≈α in (0,1), keep all odd denominators and endpoints.
The even reserve sites in a row p>sqrt(M) have distinct inverse
cofactors modulo p. The Dias da Silva–Hamidoune restricted sumset
theorem (https://doi.org/10.1112/blms/26.2.140) gives all residues
once floor(k²/4)≥p−1, where k is the number of reserves. For a small
constant c depending on α, this holds across sqrt(M)<p≤c M^(2/3).
The restricted sumset theorem/asymptotic is a paper argument, not
formalized here. The included exact modular experiment constructs
a single list satisfying every row in that band for selected finite
intervals, notably 372 rows at M=4,000,000. It does not prove the
reciprocals sum exactly to 1, and it does not refute the conjecture.
This is a limitation of medium-prime congruence relaxation alone.

Mass variant: after satisfying all rows, add only optional sites outside
every checked row; all residues remain unchanged. The script tracks
exact integer lower/upper bounds using Q=10^30 and floors Q/a, so the
reciprocal sum lies in [L/Q,(L+|S|)/Q]. At M=4,000,000, m=1,200,000,
all 372 constraints hold while the reciprocal sum differs from 1 by
at most 2.0295760981e-7 (not exactly 1). At m/M=.37 the optional sites
can be insufficient to reach 1, illustrating the importance of
choosing a central admissible ratio. The bound is exact arithmetic;
the finite witness lists and mass experiment are not Lean formalized.
