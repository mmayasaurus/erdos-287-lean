import XingOddLCM
import CosineEnergyDecay
open scoped BigOperators
namespace Erdos287

/-- A crude elementary upper bound suffices for the logarithmic Fourier budget. -/
theorem xing_odd_lcm_log_bound (Y:ℕ) (hY:0<Y) :
    Real.log (xingOddLCM Y:ℝ)≤(Y+1:ℕ)*Real.log (Y:ℝ) := by
  have hp:0<∏ n∈xingOddSet Y,n:=by
    apply Finset.prod_pos
    intro n hn
    have hh:=(xing_odd_mem Y n).mp hn
    omega
  have hd:xingOddLCM Y≤∏ n∈xingOddSet Y,n:=
    Nat.le_of_dvd hp (Finset.lcm_dvd_prod _ _)
  have hprod:(∏ n∈xingOddSet Y,n)≤Y^(Y+1):=by
    calc
      _≤∏ _n∈xingOddSet Y,Y:=Finset.prod_le_prod' (fun n hn=>(xing_odd_mem Y n).mp hn |>.1)
      _=Y^(xingOddSet Y).card:=by simp
      _≤_:=Nat.pow_le_pow_right hY (by
        have hc:=Finset.card_filter_le (s:=Finset.range (Y+1)) (p:=fun n=>n%2=1)
        simpa [xingOddSet] using hc)
  have hQ:(0:ℝ)<xingOddLCM Y:=by exact_mod_cast xing_odd_lcm_pos Y
  have hYR:(0:ℝ)<Y:=by exact_mod_cast hY
  have hh:(xingOddLCM Y:ℝ)≤(Y:ℝ)^(Y+1):=by exact_mod_cast hd.trans hprod
  calc
    _≤Real.log ((Y:ℝ)^(Y+1)):=Real.log_le_log hQ hh
    _=_:=by rw [Real.log_pow]

#print axioms xing_odd_lcm_log_bound
end Erdos287
