module
public import Std
@[expose] public section
namespace Erdos287

/-- Adding a multiple of p^(a+r) preserves divisibility by p^a and
the quotient modulo p^r, when the denominator already has factor p^v.
The modulus can use v in place of a for sharper translation. -/
theorem translated_cofactor_mod (d u k A R : Nat)
    (hA : 0 < A) (hd : d = A*u) :
    (d + k*(A*R))/A % R = u % R := by
  rw [hd, show A*u+k*(A*R) = A*(u+k*R) by rw [Nat.mul_add]; ac_rfl]
  rw [Nat.mul_div_cancel_left _ hA]
  simp

#print axioms translated_cofactor_mod
end Erdos287
