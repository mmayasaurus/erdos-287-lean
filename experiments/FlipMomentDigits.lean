module
public import Mathlib.Tactic
public import Mathlib.Data.Int.GCD
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- Cancels a digit coefficient coprime to the base: the digit is
strictly smaller than the modulus in absolute value, so it vanishes. -/
theorem moment_digit_zero (p c d : ℤ) (hp : 0<p) (hc : Int.gcd p c=1)
    (hdlo : -p<d) (hdhi : d<p) (h : p∣c*d) : d=0 := by
  have h' := Int.dvd_of_dvd_mul_right_of_gcd_one h hc
  obtain ⟨k,hk⟩ := h'
  by_contra hn
  have hkne : k≠0 := by intro hz; simp [hz] at hk; contradiction
  rcases lt_or_gt_of_ne hkne with hlt|hlt
  · have hle : k≤-1 := by omega
    have hmul := mul_le_mul_of_nonneg_left hle hp.le
    linarith
  · have hle : 1≤k := by omega
    have hmul := mul_le_mul_of_nonneg_left hle hp.le
    linarith

/-- Three exact bounded moment differences can be recovered from one
base-p digit constraint if each coefficient is coprime to p. -/
theorem three_moment_digits (p c0 c1 c2 d0 d1 d2 : ℤ)
    (hp : 0<p) (hc0 : Int.gcd p c0=1) (hc1 : Int.gcd p c1=1) (hc2 : Int.gcd p c2=1)
    (h0 : -p<d0∧d0<p) (h1 : -p<d1∧d1<p) (h2 : -p<d2∧d2<p)
    (h : p^3∣c0*d0+p*c1*d1+p^2*c2*d2) : d0=0∧d1=0∧d2=0 := by
  obtain ⟨k,hk⟩ := h
  have hz0 : p∣c0*d0 := by
    use p^2*k-c1*d1-p*c2*d2
    nlinarith [hk]
  have hd0 := moment_digit_zero p c0 d0 hp hc0 h0.1 h0.2 hz0
  have he1 : c1*d1+p*c2*d2=p^2*k := by
    apply mul_left_cancel₀ (ne_of_gt hp)
    rw [hd0] at hk
    nlinarith [hk]
  have hz1 : p∣c1*d1 := by
    use p*k-c2*d2
    nlinarith [he1]
  have hd1 := moment_digit_zero p c1 d1 hp hc1 h1.1 h1.2 hz1
  have he2 : c2*d2=p*k := by
    apply mul_left_cancel₀ (ne_of_gt hp)
    rw [hd1] at he1
    nlinarith [he1]
  have hd2 := moment_digit_zero p c2 d2 hp hc2 h2.1 h2.2 ⟨k,he2⟩
  exact ⟨hd0,hd1,hd2⟩

/-- The second-order truncated inverse is correct modulo p³. -/
theorem truncated_inverse_mod_cube (p A u t : ℤ)
    (h : p^3∣A*u-1) :
    p^3∣(A+p*t)*(u-p*t*u^2+p^2*t^2*u^3)-1 := by
  obtain ⟨k,hk⟩ := h
  use k*(1-p*t*u+p^2*t^2*u^2)+t^3*u^3
  calc
    _=(A*u-1)*(1-p*t*u+p^2*t^2*u^2)+p^3*t^3*u^3 := by ring
    _=_ := by rw [hk]; ring

/-- Integer polynomial expansion for reciprocal differences between
adjacent switch sites in the same congruence class. -/
def flipExpansion (p u v t : ℤ) : ℤ :=
  (u-v)+p*(v^2-u^2)*t+p^2*(u^3-v^3)*t^2

theorem flipExpansion_identity (p u v t : ℤ) :
    flipExpansion p u v t=(u-p*t*u^2+p^2*t^2*u^3)-(v-p*t*v^2+p^2*t^2*v^3) := by
  unfold flipExpansion
  ring

theorem flipExpansion_sum (p u v : ℤ) (S : Finset ℕ) (t : ℕ→ℤ) :
    (∑ i∈S,flipExpansion p u v (t i)) =
    (u-v)*S.card+p*(v^2-u^2)*(∑ i∈S,t i)+p^2*(u^3-v^3)*(∑ i∈S,t i^2) := by
  simp only [flipExpansion,Finset.sum_add_distrib,Finset.sum_const, nsmul_eq_mul,Finset.mul_sum]
  ring

/-- A congruent total second-order expansion, with bounded moment
differences and coprime coefficients, forces exact equality of the
count and both moments. -/
theorem flipExpansion_moment_rigid (p u v : ℤ) (S T : Finset ℕ) (t : ℕ→ℤ)
    (hp : 0<p) (hc0 : Int.gcd p (u-v)=1)
    (hc1 : Int.gcd p (v^2-u^2)=1) (hc2 : Int.gcd p (u^3-v^3)=1)
    (h0 : -p<((S.card:ℤ)-T.card)∧((S.card:ℤ)-T.card)<p)
    (h1 : -p<(∑ i∈S,t i)-(∑ i∈T,t i)∧(∑ i∈S,t i)-(∑ i∈T,t i)<p)
    (h2 : -p<(∑ i∈S,t i^2)-(∑ i∈T,t i^2)∧(∑ i∈S,t i^2)-(∑ i∈T,t i^2)<p)
    (h : p^3∣(∑ i∈S,flipExpansion p u v (t i))-(∑ i∈T,flipExpansion p u v (t i))) :
    S.card=T.card ∧ (∑ i∈S,t i)=(∑ i∈T,t i) ∧ (∑ i∈S,t i^2)=(∑ i∈T,t i^2) := by
  rw [flipExpansion_sum,flipExpansion_sum] at h
  have he : (u-v)*((S.card:ℤ)-T.card)+p*(v^2-u^2)*((∑ i∈S,t i)-(∑ i∈T,t i))+
      p^2*(u^3-v^3)*((∑ i∈S,t i^2)-(∑ i∈T,t i^2)) =
      ((u-v)*S.card+p*(v^2-u^2)*(∑ i∈S,t i)+p^2*(u^3-v^3)*(∑ i∈S,t i^2))-
      ((u-v)*T.card+p*(v^2-u^2)*(∑ i∈T,t i)+p^2*(u^3-v^3)*(∑ i∈T,t i^2)) := by ring
  rw [←he] at h
  obtain ⟨hd0,hd1,hd2⟩ := three_moment_digits p (u-v) (v^2-u^2) (u^3-v^3) _ _ _ hp hc0 hc1 hc2 h0 h1 h2 h
  exact ⟨by omega,sub_eq_zero.mp hd1,sub_eq_zero.mp hd2⟩

/-- Two inverses with the same unit denominator agree modulo q
when the denominator is coprime to q. -/
theorem congruent_inverse_unique (q A u v : ℤ) (hcop : Int.gcd q A=1)
    (hu : q∣A*u-1) (hv : q∣A*v-1) : q∣u-v := by
  apply Int.dvd_of_dvd_mul_right_of_gcd_one _ hcop
  have h := dvd_sub hu hv
  convert h using 1 <;> ring

/-- Starting with genuine modular inverses, the truncated inverse
is congruent to them at each progression site. -/
theorem flip_site_expansion (p A u v t U V : ℤ)
    (hu : p^3∣A*u-1) (hv : p^3∣(A+1)*v-1)
    (hU : p^3∣(A+p*t)*U-1) (hV : p^3∣(A+1+p*t)*V-1)
    (hcopU : Int.gcd (p^3) (A+p*t)=1)
    (hcopV : Int.gcd (p^3) (A+1+p*t)=1) :
    p^3∣(U-V)-flipExpansion p u v t := by
  have h1:=congruent_inverse_unique (p^3) (A+p*t) U _ hcopU hU (truncated_inverse_mod_cube p A u t hu)
  have h2:=congruent_inverse_unique (p^3) (A+1+p*t) V _ hcopV hV (truncated_inverse_mod_cube p (A+1) v t hv)
  rw [flipExpansion_identity]
  convert dvd_sub h1 h2 using 1 <;> ring

/-- A row of actual modular inverse differences and its polynomial
expansion have congruent aggregate mass. -/
theorem flip_site_sum_expansion (p A u v : ℤ) (S : Finset ℕ) (t U V : ℕ→ℤ)
    (hu : p^3∣A*u-1) (hv : p^3∣(A+1)*v-1)
    (hU : ∀ i∈S,p^3∣(A+p*t i)*U i-1) (hV : ∀ i∈S,p^3∣(A+1+p*t i)*V i-1)
    (hcopU : ∀ i∈S,Int.gcd (p^3) (A+p*t i)=1)
    (hcopV : ∀ i∈S,Int.gcd (p^3) (A+1+p*t i)=1) :
    p^3∣(∑ i∈S,(U i-V i))-(∑ i∈S,flipExpansion p u v (t i)) := by
  rw [←Finset.sum_sub_distrib]
  exact Finset.dvd_sum (fun i hi=>flip_site_expansion p A u v (t i) (U i) (V i) hu hv (hU i hi) (hV i hi) (hcopU i hi) (hcopV i hi))

/-- Actual modular inverse masses determine exact first two moments
when the base-p differences are bounded and the coefficients invertible. -/
theorem flip_actual_moment_rigid (p A u v : ℤ) (S T : Finset ℕ) (t U V : ℕ→ℤ)
    (hp : 0<p) (hc0 : Int.gcd p (u-v)=1)
    (hc1 : Int.gcd p (v^2-u^2)=1) (hc2 : Int.gcd p (u^3-v^3)=1)
    (hu : p^3∣A*u-1) (hv : p^3∣(A+1)*v-1)
    (hU : ∀ i∈S∪T,p^3∣(A+p*t i)*U i-1) (hV : ∀ i∈S∪T,p^3∣(A+1+p*t i)*V i-1)
    (hcopU : ∀ i∈S∪T,Int.gcd (p^3) (A+p*t i)=1)
    (hcopV : ∀ i∈S∪T,Int.gcd (p^3) (A+1+p*t i)=1)
    (h0 : -p<((S.card:ℤ)-T.card)∧((S.card:ℤ)-T.card)<p)
    (h1 : -p<(∑ i∈S,t i)-(∑ i∈T,t i)∧(∑ i∈S,t i)-(∑ i∈T,t i)<p)
    (h2 : -p<(∑ i∈S,t i^2)-(∑ i∈T,t i^2)∧(∑ i∈S,t i^2)-(∑ i∈T,t i^2)<p)
    (h : p^3∣(∑ i∈S,(U i-V i))-(∑ i∈T,(U i-V i))) :
    S.card=T.card ∧ (∑ i∈S,t i)=(∑ i∈T,t i) ∧ (∑ i∈S,t i^2)=(∑ i∈T,t i^2) := by
  classical
  have hs:=flip_site_sum_expansion p A u v S t U V hu hv
    (fun i hi=>hU i (Finset.mem_union.mpr (Or.inl hi))) (fun i hi=>hV i (Finset.mem_union.mpr (Or.inl hi)))
    (fun i hi=>hcopU i (Finset.mem_union.mpr (Or.inl hi))) (fun i hi=>hcopV i (Finset.mem_union.mpr (Or.inl hi)))
  have ht:=flip_site_sum_expansion p A u v T t U V hu hv
    (fun i hi=>hU i (Finset.mem_union.mpr (Or.inr hi))) (fun i hi=>hV i (Finset.mem_union.mpr (Or.inr hi)))
    (fun i hi=>hcopU i (Finset.mem_union.mpr (Or.inr hi))) (fun i hi=>hcopV i (Finset.mem_union.mpr (Or.inr hi)))
  apply flipExpansion_moment_rigid p u v S T t hp hc0 hc1 hc2 h0 h1 h2
  have hd := dvd_add (dvd_sub h hs) ht
  convert hd using 1 <;> ring

#print axioms flip_actual_moment_rigid
#print axioms flip_site_sum_expansion
#print axioms flip_site_expansion
#print axioms truncated_inverse_mod_cube
#print axioms three_moment_digits
#print axioms flipExpansion_moment_rigid
end Erdos287
