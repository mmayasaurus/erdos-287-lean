# Second-order flip moment digits
Lean 4.37.1. For starts A+p*t, when modular inverses of A,A+1 and
the corresponding sites exist modulo p^3, the adjacent reciprocal
difference is congruent to (u-v)+p*(v²-u²)*t+p²*(u³-v³)*t², where
u,v are inverses of A,A+1. The checked theorem flip_actual_moment_rigid
proves that two masks with equal actual modular inverse mass have
exactly equal count, index sum and index-square sum if each coefficient
is coprime to p and each signed moment difference has magnitude <p.
A sufficient bound for k choices with indices 0..T is k*max(1,T²)<p.
This addresses fixed-outside repair families, not arbitrary candidate
lists. The Python test computes inverses directly and verifies equal
residues have equal moments. It does not imply that all fibers are
singletons or that the conjecture is settled.
