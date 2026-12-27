import RowPotentialGrid
open scoped BigOperators
namespace Erdos287

/-- Four actual displacements in the [5,23] row-5 example.
The row potential removes the 10-to-11 edge and strengthens
the ordinary edge gcd by a factor of five. This is an
arithmetic gain fixture, not a new complete exclusion. -/
theorem row_five_gain_fixture :
    Int.gcd (-127481640) (Int.gcd (-74364290) (Int.gcd (-48674808) (-11589240)))=193154 ∧
    Int.gcd (-127481640) (Int.gcd (-74364290) (Int.gcd (0) (-11589240)))=965770 ∧
    (5354228880/11:ℤ)-(5354228880/10:ℤ)=-48674808 ∧
    965770 ∣ ((5354228880/11:ℤ)-(5354228880/10:ℤ))-(0-48674808) := by decide +kernel

#print axioms row_five_gain_fixture
end Erdos287
