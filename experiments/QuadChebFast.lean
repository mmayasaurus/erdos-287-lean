module
public import CosPolynomialTransfer
@[expose] public section
namespace Erdos287
/-- The doubling recurrence lets us avoid exponentially unfolding
the two-step polynomial definition at high frequencies. -/
theorem cosPoly_double (n : Nat) (x : ℝ) :
    cosPoly (2*n) (Real.cos x)=2*(cosPoly n (Real.cos x))^2-1 := by
  rw [cosPoly_eq_cos,cosPoly_eq_cos]
  push_cast
  rw [mul_assoc,Real.cos_two_mul]
theorem cosPoly_double_add (n : Nat) (x : ℝ) :
    cosPoly (2*n+1) (Real.cos x)=
      2*cosPoly n (Real.cos x)*cosPoly (n+1) (Real.cos x)-Real.cos x := by
  rw [cosPoly_eq_cos,cosPoly_eq_cos,cosPoly_eq_cos]
  push_cast
  have h := Real.two_mul_cos_mul_cos ((n:ℝ)*x) (((n:ℝ)+1)*x)
  rw [show (n:ℝ)*x-((n:ℝ)+1)*x= -x by ring,Real.cos_neg,
    show (n:ℝ)*x+((n:ℝ)+1)*x=(2*(n:ℝ)+1)*x by ring] at h
  linarith
#print axioms cosPoly_double_add
end Erdos287
