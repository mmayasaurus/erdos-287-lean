import ThreeColumnFloorTransfer
open scoped BigOperators
namespace Erdos287

/-- Concrete exact obstruction: three sites whose normalized
mass and watched quotient rows have determinant 1. Their count,
mass and carry cannot all be integers for any genuinely fractional
primitive numerator vector. -/
theorem three_det_unit_forces_denominator (t a b c K M Q A B C T : ℤ)
    (ht:0<t)
    (hk:a+b+c=t*K)
    (hm: 3*a+2*b+c=t*M)
    (hq: 2*a+b+c=t*Q)
    (hp:A*a+B*b+C*c+T*t=1) : t=1 := by
  have h := three_column_primitive_det t a b c 3 2 1 2 1 1 K M Q A B C T hk (by simpa using hm) (by simpa using hq) hp
  norm_num at h
  have h1 : t∣(1:ℤ) := by simpa using dvd_neg.mpr h
  have hh := Int.eq_one_of_dvd_one (by omega : 0≤t) h1
  exact hh

/-- Any nonzero normalized carry determinant yields a bound on
the primitive shared denominator, independent of raw carry size. -/
theorem three_floor_primitive_bound
    (C D a b c x y z t A B E K M Q r s h j : ℤ)
    (hC : 0<C) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hx : a*x=C) (hy : b*y=C) (hz : c*z=C)
    (hxy : y≤x) (hyz : z≤y) (ht:0<t)
    (hk : A+B+E=t*K)
    (hm : x*A+y*B+z*E=t*M)
    (hq : (D/a)*A+(D/b)*B+(D/c)*E=t*Q)
    (hprim : r*A+s*B+h*E+j*t=1)
    (hdet : (x-z)*(D/b-D/c)-(y-z)*(D/a-D/c)≠0) :
    t≤x-z := by
  have hd := three_column_primitive_det t A B E x y z (D/a) (D/b) (D/c) K M Q r s h j hk hm hq hprim
  have hbound := three_floor_det_bound C D a b c x y z hC ha hb hc hx hy hz hxy hyz
  have hab : t≤|(x-z)*(D/b-D/c)-(y-z)*(D/a-D/c)| := by
    obtain ⟨k,hk⟩ := hd
    have hk0 : k≠0 := by intro he; rw [he,mul_zero] at hk; exact hdet hk
    rw [hk,abs_mul,abs_of_pos ht]
    have h1 : 1≤|k| := by
      rcases le_or_gt 0 k with h|h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    calc
      t=t*1:=by ring
      _≤t*|k|:=mul_le_mul_of_nonneg_left h1 ht.le
  exact hab.trans hbound

#print axioms three_det_unit_forces_denominator
#print axioms three_floor_primitive_bound
end Erdos287
