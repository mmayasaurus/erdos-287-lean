module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Rat.Defs
@[expose] public section
namespace Erdos287
/-- Equality of adjacent reciprocal increments entails equality of
the unordered quadratic factors. In a range of positive denominators
there can be no distinct equal adjacent increments over the rationals. -/
theorem adjacent_switch_unique (u v : ℕ) (hu : 0<u) (hv : 0<v)
    (h : v*(v+1)=u*(u+1)) : u=v := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt|hlt
  · have h₂ : u*(u+1)<v*(v+1) := Nat.mul_lt_mul_of_pos_right hlt (by omega) |>.trans_le (Nat.mul_le_mul_left v (by omega))
    omega
  · have h₂ : v*(v+1)<u*(u+1) := Nat.mul_lt_mul_of_pos_right hlt (by omega) |>.trans_le (Nat.mul_le_mul_left u (by omega))
    omega

/-- A fixed rational reciprocal difference a/b maps every
realizing denominator pair to a factorization of b squared. -/
theorem difference_factorization (a b u v : ℤ) (h : b*(v-u)=a*u*v) :
    (b-a*u)*(b+a*v)=b^2 := by
  calc
    _ = b^2+a*(b*(v-u)-a*u*v) := by ring
    _ = b^2 := by rw [h,sub_self,mul_zero,add_zero]

theorem diff_pair_factor_injective (a b u v : ℤ) (ha : a≠0)
    (hf : b-a*u=b-a*v) : u=v := by
  have he : a*u=a*v := by omega
  exact mul_left_cancel₀ ha he
#print axioms adjacent_switch_unique
#print axioms difference_factorization
#print axioms diff_pair_factor_injective
end Erdos287
