import ProperPowerRelativeBudget
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
open Filter Asymptotics
open scoped Topology
namespace Erdos287

/-- Every fixed polynomial in the integer binary logarithm is
eventually smaller than the integer square root, by any fixed factor. -/
theorem eventually_log2_pow_le_sqrt (C d:ℕ) :
    ∀ᶠ n:ℕ in atTop, C*(Nat.log 2 n)^d≤n.sqrt := by
  have hr : (fun x:ℝ=>Real.log x ^ (d:ℝ)) =o[atTop] (fun x:ℝ=>x^(1/2:ℝ)) :=
    isLittleO_log_rpow_rpow_atTop (d:ℝ) (by norm_num)
  have hnat : (fun x:ℝ=>Real.log x ^ d) =o[atTop] (fun x:ℝ=>Real.sqrt x) := by
    simpa [Real.rpow_natCast,Real.sqrt_eq_rpow] using hr
  let c:ℝ:=((2:ℝ)^d)*(C:ℝ)
  have hsmall := (hnat.const_mul_left c).bound (show (0:ℝ)<1/2 by norm_num)
  have hsmallN:=tendsto_natCast_atTop_atTop.eventually hsmall
  filter_upwards [hsmallN,eventually_ge_atTop (4:ℕ)] with n hn h4
  have hnr: (4:ℝ)≤n:=by exact_mod_cast h4
  have hlog : (0:ℝ)≤Real.log n:=Real.log_nonneg (by linarith)
  have hlog2 : (1/2:ℝ)≤Real.log 2 := by
    have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  have hbase : (Nat.log 2 n:ℝ)≤2*Real.log n := by
    have h:=Real.natLog_le_logb n 2
    change (Nat.log 2 n:ℝ)≤Real.log n/Real.log 2 at h
    rw [le_div_iff₀ (Real.log_pos (by norm_num))] at h
    have hh:=mul_le_mul_of_nonneg_left hlog2 (show 0≤(Nat.log 2 n:ℝ) by positivity)
    linarith
  have hbound : (C:ℝ)*(Nat.log 2 n:ℝ)^d≤c*(Real.log n)^d := by
    calc
      _ ≤ (C:ℝ)*(2*Real.log n)^d := by gcongr
      _ = c*(Real.log n)^d := by dsimp [c]; rw [mul_pow]; ring
  have hc0:0≤c*(Real.log n)^d:=by dsimp [c]; positivity
  change ‖c * Real.log (n:ℝ)^d‖ ≤ (1/2:ℝ)*‖Real.sqrt (n:ℝ)‖ at hn
  rw [Real.norm_of_nonneg hc0,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
  have hhalf : (C:ℝ)*(Nat.log 2 n:ℝ)^d≤Real.sqrt (n:ℝ)/2:=by linarith
  have hsq : (C*(Nat.log 2 n)^d)^2≤n := by
    have hreal : ((C:ℝ)*(Nat.log 2 n:ℝ)^d)^2≤(Real.sqrt (n:ℝ))^2 := by
      gcongr
      linarith [Real.sqrt_nonneg (n:ℝ)]
    rw [Real.sq_sqrt (by positivity)] at hreal
    exact_mod_cast hreal
  exact Nat.le_sqrt'.mpr hsq

#print axioms eventually_log2_pow_le_sqrt
end Erdos287

namespace Erdos287
/-- The proper-power obstacle is negligible for logarithmically
bounded cofactors inside pools with sufficiently large logarithmic
size. The pool-size and scale inequalities remain explicit. -/
theorem eventually_polylog_power_contact_fraction
    (M A T K:ℕ→ℕ) (k C L:ℕ) (hC:0<C)
    (hM: Tendsto M atTop atTop)
    (hA:∀ n,0<A n) (hscale:∀ n,M n≤C*A n*T n)
    (hK:∀ᶠ n in atTop,K n≤L*(Nat.log 2 (M n))^k)
    (hT:∀ᶠ n in atTop,(Nat.log 2 (M n))^(k+4)≤T n) :
    ∀ D:ℕ, ∀ᶠ n in atTop,
      D*((2*K n*(Nat.log 2 (M n)))*(2*(Nat.log 2 (M n))*(Nat.log 2 (M n))))* 
      ((M n).sqrt/A n+1)≤T n := by
  intro D
  have hlog:∀ᶠ n in atTop,8*D*L≤Nat.log 2 (M n):=by
    filter_upwards [hM.eventually (eventually_ge_atTop (2^(8*D*L):ℕ))] with n hn
    exact Nat.le_log_of_pow_le (by decide) hn
  have hs:=hM.eventually (eventually_log2_pow_le_sqrt (8*C*D*L) (k+3))
  filter_upwards [hK,hT,hlog,hs] with n hnK hnT hnlog hns
  let J:=Nat.log 2 (M n)
  let B:=(2*K n*J)*(2*J*J)
  have hB:B≤4*L*J^(k+3):=by
    calc
      _ ≤ (2*(L*J^k)*J)*(2*J*J) := by dsimp [B]; gcongr
      _ = 4*L*J^(k+3) := by rw [pow_add]; ring
  have hsmallT:2*D*B≤T n:=by
    calc
      _ ≤ 2*D*(4*L*J^(k+3)) := Nat.mul_le_mul_left _ hB
      _ = (8*D*L)*J^(k+3) := by ring
      _ ≤ J*J^(k+3) := Nat.mul_le_mul_right _ hnlog
      _ = J^(k+4) := by rw [show k+4=(k+3)+1 by omega,pow_succ]; ring
      _ ≤ T n := hnT
  have hsmallM:2*C*D*B≤(M n).sqrt:=by
    calc
      _ ≤ 2*C*D*(4*L*J^(k+3)) := Nat.mul_le_mul_left _ hB
      _ = (8*C*D*L)*J^(k+3) := by ring
      _ ≤ (M n).sqrt := hns
  have hres:=power_contact_relative_budget (M n) (A n) (T n) B C D (hA n) hC (hscale n) hsmallT hsmallM
  simpa [B,J,mul_assoc] using hres

#print axioms eventually_polylog_power_contact_fraction
end Erdos287
