import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
open Filter Asymptotics
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 60000
/-- A polynomial in a fixed multiple of the scale is eventually
dominated by 2^r. -/
theorem eventual_scaled_poly (A k C:ℕ):
    ∀ᶠ r:ℕ in atTop,C*(A*r)^k≤2^r := by
  have h: (fun r:ℕ=>(r:ℝ)^k)=o[atTop] (fun r=>(2:ℝ)^r):=
    isLittleO_pow_const_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)
  have hh:(fun r:ℕ=>((C*A^k:ℕ):ℝ)*(r:ℝ)^k)=o[atTop] (fun r=>(2:ℝ)^r):=h.const_mul_left _
  filter_upwards [hh.bound (by norm_num : (0:ℝ)<1)] with r hr
  have hnon:0≤((C*A^k:ℕ):ℝ)*(r:ℝ)^k:=by positivity
  have hpos:0≤(2:ℝ)^r:=by positivity
  rw [Real.norm_of_nonneg hnon,Real.norm_of_nonneg hpos,one_mul] at hr
  have hn:C*A^k*r^k≤2^r:=by exact_mod_cast hr
  calc
    _=C*(A^k*r^k):=congrArg (fun x:ℕ=>C*x) (mul_pow A r k)
    _=C*A^k*r^k:=(mul_assoc C (A^k) (r^k)).symm
    _≤_:=hn
#print axioms eventual_scaled_poly
end Erdos287
