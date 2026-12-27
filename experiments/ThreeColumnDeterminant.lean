import Mathlib.Tactic
namespace Erdos287

/-- Three fractional coefficients with common reduced denominator t
satisfy count, cleared mass, and carry equations. Elimination forces
t to divide determinant times each numerator. -/
theorem three_column_det_divisibility
    (t a b c x y z u v w K M Q : ℤ)
    (hk : a+b+c=t*K)
    (hm : x*a+y*b+z*c=t*M)
    (hq : u*a+v*b+w*c=t*Q) :
    let det := (x-z)*(v-w)-(y-z)*(u-w)
    t∣det*a ∧ t∣det*b ∧ t∣det*c := by
  dsimp
  have ha : t∣((x-z)*(v-w)-(y-z)*(u-w))*a := by
    refine ⟨(v-w)*(M-z*K)-(y-z)*(Q-w*K),?_⟩
    linear_combination (v-w)*hm-(y-z)*hq+((y-z)*w-(v-w)*z)*hk
  have hb : t∣((x-z)*(v-w)-(y-z)*(u-w))*b := by
    refine ⟨(x-z)*(Q-w*K)-(u-w)*(M-z*K),?_⟩
    linear_combination (x-z)*hq-(u-w)*hm+((u-w)*z-(x-z)*w)*hk
  have hc : t∣((x-z)*(v-w)-(y-z)*(u-w))*c := by
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    refine ⟨((x-z)*(v-w)-(y-z)*(u-w))*K-A-B,?_⟩
    linear_combination ((x-z)*(v-w)-(y-z)*(u-w))*hk-hA-hB
  exact ⟨ha,hb,hc⟩

/-- A joint Bézout normalization (primitive common numerator vector)
forces the denominator itself to divide every nonzero determinant. -/
theorem three_column_primitive_det
    (t a b c x y z u v w K M Q A B C T : ℤ)
    (hk : a+b+c=t*K)
    (hm : x*a+y*b+z*c=t*M)
    (hq : u*a+v*b+w*c=t*Q)
    (hprim : A*a+B*b+C*c+T*t=1) :
    t∣(x-z)*(v-w)-(y-z)*(u-w) := by
  let d := (x-z)*(v-w)-(y-z)*(u-w)
  obtain ⟨ha,hb,hc⟩ := three_column_det_divisibility t a b c x y z u v w K M Q hk hm hq
  change t∣d*a at ha
  change t∣d*b at hb
  change t∣d*c at hc
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  obtain ⟨p,hp⟩ := hc
  change t∣d
  refine ⟨A*r+B*s+C*p+T*d,?_⟩
  linear_combination -d*hprim+A*hr+B*hs+C*hp

/-- For monotone mass columns x≥y≥z, subtracting the mass-proportional
part of a quotient column leaves fractional errors in [0,1]. The
three-column determinant has magnitude at most the mass span. -/
theorem normalized_three_det_bound (x y z u v w e f h R : ℚ)
    (hxy : y≤x) (hyz : z≤y)
    (he : 0≤e ∧ e≤1) (hf : 0≤f ∧ f≤1) (hh : 0≤h ∧ h≤1)
    (hu : u=R*x-e) (hv : v=R*y-f) (hw : w=R*z-h) :
    |(x-z)*(v-w)-(y-z)*(u-w)|≤x-z := by
  rw [hu,hv,hw]
  have h1 : (x-z)*(R*y-f-(R*z-h))-(y-z)*(R*x-e-(R*z-h)) =
      (y-z)*e+(x-y)*h-(x-z)*f := by ring
  rw [h1,abs_le]
  have hA := mul_nonneg (sub_nonneg.mpr hyz) he.1
  have hB := mul_nonneg (sub_nonneg.mpr hxy) hh.1
  have hC := mul_le_mul_of_nonneg_left hf.2 (sub_nonneg.mpr (hyz.trans hxy))
  have hD := mul_le_mul_of_nonneg_left he.2 (sub_nonneg.mpr hyz)
  have hE := mul_le_mul_of_nonneg_left hh.2 (sub_nonneg.mpr hxy)
  have hF := mul_nonneg (sub_nonneg.mpr (hyz.trans hxy)) hf.1
  constructor <;> nlinarith only [hA,hB,hC,hD,hE,hF]

#print axioms three_column_primitive_det
#print axioms normalized_three_det_bound
end Erdos287
