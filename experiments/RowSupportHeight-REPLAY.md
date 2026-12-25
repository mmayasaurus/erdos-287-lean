# Prime-power row support via numerator height
Checked using Lean 4.37.1 with the existing checked dependency chain:
`lake env lean RowSupportHeight.lean` (with this archive's modules on LEAN_PATH).
For a hypothetical exact unit sum, the unreduced numerator of the
selected p^(t+1)-quotient row is divisible by p. If the row is nonempty
and its t' cofactors are bounded by K, its positive numerator is at most
t' K^(t'-1). Hence p is at most that value. With distinct ordered
cofactors one can replace this by the exact numerator of the t' largest
possible cofactors at most K. This is a table-free necessary constraint,
not a sufficient condition or an all-scale exclusion. For example, p=61,
K=5 forces at least four chosen multiples if the row is nonempty, whereas
the coarser bound permits three. p=137,K=5 also requires at least four.
The Python experiment enumerates small cofactor menus solely to compare
the support lower bound with exact modular feasibility. The Lean lemmas
themselves do not enumerate menus. All checked with standard axioms.
