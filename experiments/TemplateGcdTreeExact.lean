module
public import TemplateCollisionCRT
@[expose] public section
namespace Erdos287
/-- A product of moduli is a valid multiple of each child.
Remainders can be passed down a product tree with no change in
any smaller modular residue. -/
theorem template_remainder_descend (x m n : Nat) (hd : m∣n) :
    (x%n)%m=x%m := by
  exact Nat.mod_mod_of_dvd x hd

theorem template_square_remainder_descend (x m n : Nat) (hd : m∣n) :
    (x%(n*n))%(m*m)=x%(m*m) := by
  exact template_remainder_descend x (m*m) (n*n) (Nat.mul_dvd_mul hd hd)

/-- The product-tree leaf computes precisely the gcd with
the product of all other leaves, even when obtained from a
parent's already reduced square residue. -/
theorem template_tree_leaf (d M P : Nat) (hd : 0<d) (hm : d∣M) :
    Nat.gcd d ((((d*P)%(M*M))%(d*d))/d)=Nat.gcd d P := by
  rw [template_square_remainder_descend (d*P) d M hm]
  exact batch_gcd_detection d P hd
#print axioms template_remainder_descend
#print axioms template_square_remainder_descend
#print axioms template_tree_leaf
end Erdos287
