import XingConstantProductDifference
namespace Erdos287
open scoped BigOperators
open Polynomial
noncomputable section
/-- Same-count, same-sum offsets from the actual prime-197 cofactor
row (9..17) examined in PacketDyadicFixture: the two selections
can never contribute equal rational mass at any positive translation. -/
theorem xing_prime197_constant_difference (L:ℚ) (hL:0<L):
    (∑ x∈({1,2}:Finset ℤ),(1:ℚ)/(L+x))<
    ∑ x∈({0,3}:Finset ℤ),(1:ℚ)/(L+x):=by
  apply xing_constant_product_difference_sign _ _ (-2) L hL
  · decide
  · decide
  · decide
  · norm_num [xingShiftProduct,Finset.prod_insert]
    norm_num [Polynomial.C_ofNat] <;> ring
  · norm_num
theorem xing_three_constant_difference (L:ℚ) (hL:0<L):
    (∑ x∈({1,2,6}:Finset ℤ),(1:ℚ)/(L+x))<
    ∑ x∈({0,4,5}:Finset ℤ),(1:ℚ)/(L+x):=by
  apply xing_constant_product_difference_sign _ _ (-12) L hL
  · decide
  · decide
  · decide
  · norm_num [xingShiftProduct,Finset.prod_insert]
    norm_num [Polynomial.C_ofNat] <;> ring
  · norm_num
#print axioms xing_prime197_constant_difference
#print axioms xing_three_constant_difference
end
end Erdos287
