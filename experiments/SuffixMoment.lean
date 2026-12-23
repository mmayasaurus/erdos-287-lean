module
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
@[expose] public section
namespace Erdos287

/-- Finite expansion of a reciprocal in powers of its offset from the
    right endpoint. The remainder is exact, not an asymptotic. -/
def recipApprox (M x : ℚ) : Nat→ℚ
  | 0=>1/M
  | n+1=>recipApprox M x n + x^(n+1)/M^(n+2)

theorem reciprocal_expansion (M x : ℚ) (hM : M≠0) (hx : M-x≠0) (n : Nat) :
    1/(M-x)=recipApprox M x n + x^(n+1)/(M^(n+1)*(M-x)) := by
  induction n with
  | zero =>
    simp [recipApprox]
    field_simp
    ring
  | succ n ih =>
    calc
      1/(M-x) = recipApprox M x n + x^(n+1)/(M^(n+1)*(M-x)) := ih
      _ = recipApprox M x (n+1) + x^(n+1+1)/(M^(n+1+1)*(M-x)) := by
        rw [recipApprox]
        have h : n+2=n+1+1 := by omega
        rw [h, pow_succ x (n+1),pow_succ M (n+1)]
        field_simp
        ring

theorem reciprocal_remainder_bound (M D x : ℚ) (hM : 0<M) (hD : D<M)
    (hx : 0≤x ∧ x≤D) (n : Nat) :
    0≤1/(M-x)-recipApprox M x n ∧
      1/(M-x)-recipApprox M x n ≤ D^(n+1)/(M^(n+1)*(M-D)) := by
  have hMD : 0<M-D := sub_pos.mpr hD
  have hMx : 0<M-x := sub_pos.mpr (lt_of_le_of_lt hx.2 hD)
  have hpow : 0<M^(n+1) := pow_pos hM _
  have hDD : 0≤D := hx.1.trans hx.2
  rw [reciprocal_expansion M x hM.ne' hMx.ne' n]
  rw [add_sub_cancel_left]
  constructor
  · exact div_nonneg (pow_nonneg hx.1 _) (mul_nonneg hpow.le hMx.le)
  · apply div_le_div₀ (pow_nonneg hDD _) (pow_le_pow_left₀ hx.1 hx.2 _) (mul_pos hpow hMD)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 _) hpow.le

theorem list_sum_remainder (M D : ℚ) (xs : List ℚ) (hM : 0<M) (hD : D<M)
    (h : ∀ x∈xs,0≤x ∧ x≤D) (n : Nat) :
    0≤(xs.map (fun x=>1/(M-x))).sum-(xs.map (fun x=>recipApprox M x n)).sum ∧
      (xs.map (fun x=>1/(M-x))).sum-(xs.map (fun x=>recipApprox M x n)).sum ≤
        (xs.length:ℚ)*(D^(n+1)/(M^(n+1)*(M-D))) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := reciprocal_remainder_bound M D x hM hD (h x (by simp)) n
    have ht := ih (fun y hy=>h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [hx.1,hx.2,ht.1,ht.2]

/-- A two-site suffix with known rational target has a square discriminant,
    independent of prime-row constraints. -/
theorem two_site_square (a d u v : ℤ)
    (h : u*a*(a+d)=v*(2*a+d)) :
    ∃ s : ℤ,s^2=u^2*d^2+4*v^2 := by
  refine ⟨2*u*a+u*d-2*v,?_⟩
  calc
    _ = u^2*d^2+4*v^2+4*u*(u*a*(a+d)-v*(2*a+d)) := by ring
    _ = _ := by rw [h]; ring

theorem two_site_factorization (a d u v : ℤ)
    (h : u*a*(a+d)=v*(2*a+d)) :
    (u*a-v)*(u*(a+d)-v)=v^2 := by
  calc
    _ = u*(u*a*(a+d)-v*(2*a+d))+v^2 := by ring
    _ = _ := by rw [h]; ring


/-- If a known rational remainder determines an integer moment to an
    interval of width < 1, there is at most one such integer. -/
theorem integer_interval_unique (R E : ℚ) (u v : ℤ)
    (hE : E<1) (hu : 0≤R-u ∧ R-u≤E)
    (hv : 0≤R-v ∧ R-v≤E) : u=v := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt|hlt
  · have hh : ((u:ℚ)+1)≤v := by exact_mod_cast (show u+1≤v by omega)
    linarith [hu.2,hv.1]
  · have hh : ((v:ℚ)+1)≤u := by exact_mod_cast (show v+1≤u by omega)
    linarith [hv.2,hu.1]

/-- Prefix residual, after subtracting the previously fixed terms,
    determines the next moment whenever the width condition holds. -/
theorem suffix_moment_unique (M E R : ℚ) (n : Nat) (u v : ℤ)
    (hM : 0<M) (hE : E*M^(n+1)<1)
    (hu : 0≤R-(u:ℚ)/M^(n+1) ∧ R-(u:ℚ)/M^(n+1)≤E)
    (hv : 0≤R-(v:ℚ)/M^(n+1) ∧ R-(v:ℚ)/M^(n+1)≤E) :
    u=v := by
  have hp : 0<M^(n+1) := pow_pos hM _
  apply integer_interval_unique (R*M^(n+1)) (E*M^(n+1)) u v hE
  · have h1 := mul_nonneg hu.1 hp.le
    have h2 := mul_le_mul_of_nonneg_right hu.2 hp.le
    have he : (R-(u:ℚ)/M^(n+1))*M^(n+1)=R*M^(n+1)-(u:ℚ) := by
      field_simp
    rw [he] at h1 h2
    exact ⟨h1,h2⟩
  · have h1 := mul_nonneg hv.1 hp.le
    have h2 := mul_le_mul_of_nonneg_right hv.2 hp.le
    have he : (R-(v:ℚ)/M^(n+1))*M^(n+1)=R*M^(n+1)-(v:ℚ) := by
      field_simp
    rw [he] at h1 h2
    exact ⟨h1,h2⟩

#print axioms suffix_moment_unique

#print axioms reciprocal_expansion
#print axioms reciprocal_remainder_bound
#print axioms list_sum_remainder
#print axioms two_site_square
#print axioms two_site_factorization
end Erdos287
