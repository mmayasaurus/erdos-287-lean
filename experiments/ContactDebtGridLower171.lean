import ContactDebtInterval171
open scoped BigOperators
namespace Erdos287

theorem debt171_grid_lower (S:Finset ℕ) (hS:S⊆Finset.Icc 26 171)
    (hg:gapSafe S 26 171) (hs:gridMass S=1):
    (175:ℚ)/2520≤∑ p∈debt171Rows,gridMass (S.filter (fun n=>p∣n)) := by
  let x:ℚ:=∑ p∈debt171Rows,gridMass (S.filter (fun n=>p∣n))
  have hx:x.den∣2520:=by
    rw [←debt171_grid_value]
    apply sum_den_dvd_common
    intro p hp
    exact (debt171_cofactor_grid S p hp hS hs).trans (Finset.dvd_lcm hp)
  have hl:(53:ℚ)/765≤x:=debt171_mass_lower S hS hg hs
  obtain ⟨k,hk⟩:=hx
  have hden:0<x.den:=x.den_pos
  have hn:0≤x.num:=Rat.num_nonneg.mpr (by linarith)
  have hgrid:x=(x.num*k:ℤ)/2520:=by
    calc
      x=(x.num:ℚ)/x.den:=(Rat.num_div_den x).symm
      _=(x.num*k:ℤ)/2520:=by
        have hq:(2520:ℚ)=(x.den:ℚ)*(k:ℚ):=by exact_mod_cast hk
        have hk0:0<k:=by
          by_contra! h
          have hz:k=0:=by omega
          rw [hz,mul_zero] at hk
          omega
        push_cast
        field_simp
        nlinarith
  have hl':(53:ℚ)/765≤(x.num*k:ℤ)/2520:=by rwa [←hgrid]
  have hlow:175≤x.num*(k:ℤ):=by
    have hq:(174:ℚ)<(x.num*k:ℤ):=by push_cast at hl' ⊢;linarith
    exact (by exact_mod_cast hq : (174:ℤ)<x.num*(k:ℤ))
  change (175:ℚ)/2520≤x
  rw [hgrid]
  have hlow':(175:ℚ)≤(x.num*k:ℤ):=by exact_mod_cast hlow
  linarith
#print axioms debt171_grid_lower
end Erdos287
