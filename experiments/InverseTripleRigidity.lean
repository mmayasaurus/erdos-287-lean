import Mathlib.Tactic
open scoped BigOperators
namespace InverseTripleRigidity

/-- A signed three-cofactor zero can have two positive and one negative
term, giving an exact Egyptian-fraction relation. -/
theorem three_signed_clear (p a b c u v w x y z : ℤ)
    (hu : p∣a*u-1) (hv : p∣b*v-1) (hw : p∣c*w-1)
    (hs : p∣x*u+y*v+z*w) :
    p∣x*b*c+y*a*c+z*a*b := by
  obtain ⟨h,hh⟩ := hs
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  obtain ⟨k,hk⟩ := hw
  use a*b*c*h-x*b*c*i-y*a*c*j-z*a*b*k
  calc
    _ = a*b*c*(x*u+y*v+z*w)-x*b*c*(a*u-1)-y*a*c*(b*v-1)-z*a*b*(c*w-1) := by ring
    _ = _ := by rw [hh,hi,hj,hk]; ring

theorem three_signed_exact (p a b c u v w x y z : ℤ)
    (hp : 0<p) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hsize : a*b+a*c+b*c<p)
    (hu : p∣a*u-1) (hv : p∣b*v-1) (hw : p∣c*w-1)
    (hx : -1≤x ∧ x≤1) (hy : -1≤y ∧ y≤1) (hz : -1≤z ∧ z≤1)
    (hs : p∣x*u+y*v+z*w) :
    x*b*c+y*a*c+z*a*b=0 := by
  obtain ⟨k,hk⟩ := three_signed_clear p a b c u v w x y z hu hv hw hs
  have hl : -p<x*b*c+y*a*c+z*a*b := by
    nlinarith [mul_nonneg (show 0≤x+1 by omega) (mul_nonneg hb.le hc.le),
      mul_nonneg (show 0≤y+1 by omega) (mul_nonneg ha.le hc.le),
      mul_nonneg (show 0≤z+1 by omega) (mul_nonneg ha.le hb.le)]
  have hh : x*b*c+y*a*c+z*a*b<p := by
    nlinarith [mul_nonneg (show 0≤1-x by omega) (mul_nonneg hb.le hc.le),
      mul_nonneg (show 0≤1-y by omega) (mul_nonneg ha.le hc.le),
      mul_nonneg (show 0≤1-z by omega) (mul_nonneg ha.le hb.le)]
  have hk0 : k=0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · nlinarith [mul_le_mul_of_nonneg_left (show k≤-1 by omega) hp.le]
    · nlinarith [mul_le_mul_of_nonneg_left (show 1≤k by omega) hp.le]
  simp [hk0] at hk
  exact hk

/-- Ordered distinct cofactors can have a nontrivial exact signed
cancellation only when the smallest is the harmonic sum of the other two. -/
theorem ordered_triple_rigid (a b c x y z : ℤ)
    (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hexc : b*c≠a*b+a*c)
    (hx : -1≤x ∧ x≤1) (hy : -1≤y ∧ y≤1) (hz : -1≤z ∧ z≤1)
    (h : x*b*c+y*a*c+z*a*b=0) : x=0 ∧ y=0 ∧ z=0 := by
  have hb : 0<b := by omega
  have hc : 0<c := by omega
  have h1 : a*b<a*c := by nlinarith [mul_pos ha (show 0<c-b by omega)]
  have h2 : a*c<b*c := by nlinarith [mul_pos hc (show 0<b-a by omega)]
  have hp1 : 0<a*b := mul_pos ha hb
  have hp2 : 0<a*c := mul_pos ha hc
  have hp3 : 0<b*c := mul_pos hb hc
  obtain ⟨hxl,hxh⟩ := hx
  obtain ⟨hyl,hyh⟩ := hy
  obtain ⟨hzl,hzh⟩ := hz
  interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num at h ⊢ <;> first | omega | nlinarith | exact hexc (by nlinarith) | tauto


theorem exact_exception : (1:ℚ)/2=(1:ℚ)/3+(1:ℚ)/6 := by norm_num

theorem triple_row_rigid (p a b c u v w x y z : ℤ)
    (hp : 0<p) (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hsize : a*b+a*c+b*c<p) (hexc : b*c≠a*b+a*c)
    (hu : p∣a*u-1) (hv : p∣b*v-1) (hw : p∣c*w-1)
    (hx : -1≤x ∧ x≤1) (hy : -1≤y ∧ y≤1) (hz : -1≤z ∧ z≤1)
    (hs : p∣x*u+y*v+z*w) :
    x=0 ∧ y=0 ∧ z=0 :=
  ordered_triple_rigid a b c x y z ha hab hbc hexc hx hy hz
    (three_signed_exact p a b c u v w x y z hp ha (by omega) (by omega) hsize hu hv hw hx hy hz hs)

#print axioms triple_row_rigid
#print axioms exact_exception
end InverseTripleRigidity
