import Mathlib.Tactic
namespace Erdos287
/-- Equal reciprocal increments are parametrized by factor pairs of K².
This is the two-term unit-fraction identity in difference form. -/
theorem reciprocal_pair_factor (K x y:ℕ) (hK:0 < K) (hx:0 < x) (hy:0 < y)
    (h:(1:ℚ)/x-1/y=1/K) :
    x<K ∧ y>x ∧ (K-x)*(K+y)=K^2 := by
  have hK' : 0 < (K:ℚ) := by exact_mod_cast hK
  have hx' : 0 < (x:ℚ) := by exact_mod_cast hx
  have hy' : 0 < (y:ℚ) := by exact_mod_cast hy
  have he : (K:ℚ)*((y:ℚ)-x)=x*y := by
    field_simp at h
    nlinarith
  have hpos : 0 < (K:ℚ)*((y:ℚ)-x) := by rw [he]; positivity
  have hlt : (x:ℚ)<y := by
    by_contra! hh
    nlinarith only [hpos,mul_nonpos_of_nonneg_of_nonpos hK'.le (sub_nonpos.mpr hh)]
  have hxy : (K:ℚ)*x=((K:ℚ)-x)*y := by nlinarith only [he]
  have hpos' : 0 < ((K:ℚ)-x)*y := by rw [←hxy]; positivity
  have hlt' : (x:ℚ)<K := by
    by_contra! hh
    nlinarith only [hpos',mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hy'.le]
  have hltN : x<K := by exact_mod_cast hlt'
  refine ⟨hltN,by exact_mod_cast hlt,?_⟩
  have hprod : ((K:ℚ)-x)*(K+y)=(K:ℚ)^2 := by nlinarith only [he]
  rw [←Nat.cast_sub hltN.le,←Nat.cast_add,←Nat.cast_mul,←Nat.cast_pow] at hprod
  exact_mod_cast hprod

theorem reciprocal_pair_factor_converse (K x y:ℕ) (hK:0 < K) (hx:0 < x) (hy:0 < y)
    (hxl:x ≤ K) (h:(K-x)*(K+y)=K^2) : (1:ℚ)/x-1/y=1/K := by
  have h' : ((K:ℚ)-x)*(K+y)=(K:ℚ)^2 := by
    exact_mod_cast (show ((K-x:ℕ):ℚ)*((K+y:ℕ):ℚ)=((K^2:ℕ):ℚ) by exact_mod_cast h)
  have hK' : (K:ℚ)≠0 := by exact_mod_cast hK.ne'
  have hx' : (x:ℚ)≠0 := by exact_mod_cast hx.ne'
  have hy' : (y:ℚ)≠0 := by exact_mod_cast hy.ne'
  field_simp
  nlinarith only [h']

#print axioms reciprocal_pair_factor
#print axioms reciprocal_pair_factor_converse
end Erdos287
