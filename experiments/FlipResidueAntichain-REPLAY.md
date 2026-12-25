# Positive flip weights and Sperner bounds
Lean 4.37.1 with Mathlib.Combinatorics.SetFamily.LYM. The exact integer
increment for switching from d+1 to d, when d(d+1) divides common
denominator L, is L/(d(d+1)), a positive integer. Every fixed exact
weight fiber is an antichain and Mathlib's Sperner theorem bounds its
cardinality by the middle binomial coefficient. For a residue class
modulo Q, each strict inclusion in the same class increases the weight
by at least Q; if the total available increment is less than Q, the
class itself is an antichain. Without this assumption, split by the
integer quotient: at most floor(total/Q)+1 fibers, each Sperner-bounded.
These are necessary counting bounds for families of independent
binary choices, not a proof that such a family contains no solution.
The sharper generalized Sperner bound for long chains is not formalized here.
