# Affine presieve

For a candidate p=A*z+1, and r not dividing A, compute the inverse c
of A modulo r. Reject p exactly when z is congruent to r-c modulo r.
Lean theorem affine_sieve proves this equivalence. The benchmark tests
1000 fixed seeded coefficients, identical 640 survivors, 1.0793 s vs
0.1117 s (~9.66x faster presieving); no implication for end-to-end prime
search speed or hit rate. Search script w131_affine_search.py uses
the coefficient test for p and the original direct test for q.
