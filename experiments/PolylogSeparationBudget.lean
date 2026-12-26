import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
open Filter Asymptotics
open scoped Topology
namespace Erdos287

/-- For any fixed constants, the polynomial in log(log M) supplied
by a logarithmic-form estimate is eventually smaller than log M.
Use x=log M when applying this lemma. -/
theorem eventually_log_power_small (C:ℝ) (d:ℕ) :
    ∀ᶠ x:ℝ in atTop, C*(Real.log x)^d < x/2 := by
  have h : (fun x:ℝ=>C*(Real.log x)^d)=o[atTop] (fun x:ℝ=>x) :=
    (Real.isLittleO_pow_log_id_atTop (n:=d)).const_mul_left C
  filter_upwards [h.bound (by norm_num : (0:ℝ)<1/4),eventually_gt_atTop (1:ℝ)] with x hx hx1
  rw [Real.norm_of_nonneg (show 0≤x by linarith),Real.norm_eq_abs] at hx
  have ht:=le_abs_self (C*(Real.log x)^d)
  linarith

/-- This is the asymptotic numerical part of the top-power
separation criterion, independent of any transcendence theorem. -/
theorem eventually_polylog_separation_budget :
    ∀ᶠ x:ℝ in atTop,∀ B E:ℝ,1≤B→B≤x^4→1≤E→E≤x^4→
      (10^14*(1+Real.log B)^4+1)*(1+Real.log E)+Real.log B<x := by
  filter_upwards [eventually_log_power_small (10^19:ℝ) 5,eventually_ge_atTop (Real.exp 1), eventually_gt_atTop (1:ℝ)] with x hx hxe hx1
  intro B E hB hBx hE hEx
  have hl:1≤Real.log x:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hxe
  have hb:0≤Real.log B:=Real.log_nonneg hB
  have he:0≤Real.log E:=Real.log_nonneg hE
  have hbl:Real.log B≤4*Real.log x:=by
    rw [show 4*Real.log x=Real.log (x^4) by rw [Real.log_pow];norm_num]
    exact Real.log_le_log (by linarith) hBx
  have hel:Real.log E≤4*Real.log x:=by
    rw [show 4*Real.log x=Real.log (x^4) by rw [Real.log_pow];norm_num]
    exact Real.log_le_log (by linarith) hEx
  have hb5:1+Real.log B≤5*Real.log x:=by linarith
  have he5:1+Real.log E≤5*Real.log x:=by linarith
  have hpow:(1+Real.log B)^4≤(5*Real.log x)^4:=pow_le_pow_left₀ (by linarith) hb5 _
  have h5:0≤(5*Real.log x)^4:=by positivity
  have hmain:(10^14*(1+Real.log B)^4+1)*(1+Real.log E)≤(10^14*(5*Real.log x)^4+1)*(5*Real.log x):=by
    gcongr
  have hl5:Real.log x≤(Real.log x)^5:=by
    simpa using (pow_le_pow_right₀ hl (show 1≤5 by decide))
  calc
    _≤(10^14*(5*Real.log x)^4+1)*(5*Real.log x)+4*Real.log x:=add_le_add hmain hbl
    _≤(10^19:ℝ)*(Real.log x)^5:=by nlinarith [hl5, show 0≤(Real.log x)^5 by positivity]
    _<x/2:=hx
    _<x:=by linarith
#print axioms eventually_log_power_small
#print axioms eventually_polylog_separation_budget
end Erdos287
