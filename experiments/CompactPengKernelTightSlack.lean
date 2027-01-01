import Mathlib.Tactic
namespace Erdos287.CompactPole
/-- For a kernel with h = (99/100) δ / (k log k), the Chebyshev
budget for the cutoff 0.995 δ is 39204/(log k)^2; this is the
numerical part of the proposed replacement of Peng's Lemma 3.2.
It does not by itself prove a revised kernel or analytic tail. -/
theorem tighter_variance_formula (delta ell : ℚ) (hd : 0<delta)
    (he : 0<ell) :
    ((99/100*delta/ell)^2)/((995/1000-99/100)*delta)^2 =
      39204/ell^2 := by
  field_simp
  <;> ring

theorem tighter_cutoff_rounding (delta ell : ℚ) (hd : 0<delta)
    (he : 800<ell) :
    4*((99/100)*delta/ell)<(5/1000)*delta := by
  have hp : (0:ℚ)<ell := by linarith
  have h1:(4:ℚ)*(99/100)*delta < ((5/1000)*delta)*ell := by
    nlinarith [mul_pos hd (show 0<ell-800 by linarith)]
  calc
    _ = (4*(99/100)*delta)/ell := by ring
    _ < _ := (div_lt_iff₀ hp).2 h1

theorem tighter26_budget :
    (2750:ℚ)<(99/100)*(1/3200)*(69/100)*12900000 := by norm_num

theorem tighter145_budget :
    (59000:ℚ)<(99/100)*(1/1000000)*(69/100)*86400000000 := by norm_num

theorem tighter26_variance :
    (39204:ℚ)/((69/100)*12900000)^2 < 1/1000000000 := by norm_num

theorem tighter145_variance :
    (39204:ℚ)/((69/100)*86400000000)^2 < 1/1000000000 := by norm_num

theorem tighter_ratio_budget :
    (1-1/1000000000:ℚ)/(1+1/1000000000) > 1-1/10000000 ∧
    (1+1/1000000000:ℚ)/(1-1/1000000000) < 1+1/10000000 := by norm_num

#print axioms tighter_variance_formula
#print axioms tighter_cutoff_rounding
#print axioms tighter26_budget
#print axioms tighter145_budget
#print axioms tighter26_variance
#print axioms tighter145_variance
#print axioms tighter_ratio_budget
end Erdos287.CompactPole
