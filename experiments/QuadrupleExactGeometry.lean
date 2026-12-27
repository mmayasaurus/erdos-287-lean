import QuadruplePartnerBudget
open scoped BigOperators
namespace Erdos287

theorem quadruple_exact_factor (p H x y z w:ℤ)
    (hp:0<p) (hx:|x|≤H) (hy:|y|≤H) (hz:|z|≤H) (hw:|w|≤H)
    (h:p∣(x+y)*z*w+x*y*(z+w))
    (hsize:4*H^3<p):
    (x+y)*z*w+x*y*(z+w)=0:=by
  obtain ⟨k,hk,he⟩:=quadruple_factor p H x y z w hp hx hy hz hw h
  obtain ⟨j,hj⟩:=h
  have hH:0≤H:=(abs_nonneg x).trans hx
  have hab(u v t:ℤ) (hu:|u|≤H) (hv:|v|≤H) (ht:|t|≤H):|u*v*t|≤H^3:=by
    rw [abs_mul,abs_mul,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul hu hv (abs_nonneg _) hH) ht (abs_nonneg _) (mul_nonneg hH hH)
  have h1:=hab x z w hx hz hw
  have h2:=hab y z w hy hz hw
  have h3:=hab x y z hx hy hz
  have h4:=hab x y w hx hy hw
  have h5:|x*z*w+y*z*w+x*y*z+x*y*w|≤4*H^3:=by
    linarith [abs_add_le (x*z*w+y*z*w+x*y*z) (x*y*w),abs_add_le (x*z*w+y*z*w) (x*y*z),abs_add_le (x*z*w) (y*z*w)]
  have hsum:x*z*w+y*z*w+x*y*z+x*y*w=p*j:=by nlinarith [hj]
  rw [hsum,abs_mul,abs_of_pos hp] at h5
  have hj0:|j|=0:=by
    by_contra h
    have h1:1≤|j|:=by have h2:=abs_nonneg j;omega
    nlinarith
  rw [abs_eq_zero.mp hj0,mul_zero] at hj
  exact hj

/-- When four distinct cofactors fit within a factor of three,
a singleton can never balance the other three. -/
theorem narrow_quad_no_singleton (a b c d:ℚ)
    (ha:0<a) (hab:a<b) (hbc:b<c) (hcd:c<d) (hspan:d≤3*a):
    1/a<1/b+1/c+1/d:=by
  have hb:0<b:=ha.trans hab
  have hc:0<c:=hb.trans hbc
  have hd:0<d:=hc.trans hcd
  have h1:1/d<1/b:=(div_lt_div_iff_of_pos_left (by norm_num) hd hb).mpr (hbc.trans hcd)
  have h2:1/d<1/c:=(div_lt_div_iff_of_pos_left (by norm_num) hd hc).mpr hcd
  have h3:1/a≤3/d:=(div_le_div_iff₀ ha hd).mpr (by linarith)
  rw [show (3:ℚ)/d=1/d+1/d+1/d by ring] at h3
  linarith

/-- The only possible two-versus-two sign split is extremes
against the inner two. -/
theorem ordered_quad_pairing (a b c d:ℚ) (ha:0<a)
    (hab:a<b) (hbc:b<c) (hcd:c<d):
    1/c+1/d<1/a+1/b ∧ 1/b+1/d<1/a+1/c:=by
  have hb:0<b:=ha.trans hab
  have hc:0<c:=hb.trans hbc
  have hd:0<d:=hc.trans hcd
  have h1:1/c<1/a:=(div_lt_div_iff_of_pos_left (by norm_num) hc ha).mpr (hab.trans hbc)
  have h2:1/d<1/b:=(div_lt_div_iff_of_pos_left (by norm_num) hd hb).mpr (hbc.trans hcd)
  have h3:1/b<1/a:=(div_lt_div_iff_of_pos_left (by norm_num) hb ha).mpr hab
  have h4:1/d<1/c:=(div_lt_div_iff_of_pos_left (by norm_num) hd hc).mpr hcd
  constructor <;> linarith
#print axioms quadruple_exact_factor
#print axioms narrow_quad_no_singleton
#print axioms ordered_quad_pairing
end Erdos287
