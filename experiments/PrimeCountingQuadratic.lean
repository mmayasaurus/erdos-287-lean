import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.WeakPNT
import JointSievedExplicitRate
open Filter Asymptotics
open scoped Topology
namespace Erdos287

/-- PNT implies that the first r primes are eventually available
below r². The loose polynomial estimate is sufficient for a
logarithmic growing-prime budget. -/
theorem eventually_prime_count_quadratic :
    ∀ᶠ r:ℕ in atTop, r≤Nat.primeCounting (r^2) := by
  have hpos:∀ᶠ x:ℝ in atTop, (x/Real.log x)≠0:=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact ne_of_gt (div_pos (by linarith) (Real.log_pos hx))
  have hlim: Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)/(x/Real.log x)) atTop (𝓝 1):=
    (isEquivalent_iff_tendsto_one hpos).mp Nat.isEquivalent_primeCounting
  have hhalf:∀ᶠ x:ℝ in atTop,(1/2:ℝ)<(Nat.primeCounting ⌊x⌋₊:ℝ)/(x/Real.log x):=
    hlim.eventually (lt_mem_nhds (show (1/2:ℝ)<1 by norm_num))
  have hlog:∀ᶠ x:ℝ in atTop, ‖Real.log x‖≤(1/2:ℝ)*‖x^(1/2:ℝ)‖:=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound (by norm_num)
  have htop:Tendsto (fun r:ℕ=>(r:ℝ)^2) atTop atTop:=
    (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually hhalf,htop.eventually hlog,eventually_gt_atTop (2:ℕ)] with r hh hl hr
  have hrp:(0:ℝ)<r:=by exact_mod_cast (show 0<r by omega)
  have hsq:1<(r:ℝ)^2:=by
    have h:(2:ℝ)<r:=by exact_mod_cast hr
    nlinarith
  have hlogp:0<Real.log ((r:ℝ)^2):=Real.log_pos hsq
  have hroot:((r:ℝ)^2)^(1/2:ℝ)=r:=by
    rw [←Real.sqrt_eq_rpow,Real.sqrt_sq hrp.le]
  rw [Real.norm_of_nonneg hlogp.le,hroot,Real.norm_of_nonneg hrp.le] at hl
  have hfloor:⌊(r:ℝ)^2⌋₊=r^2:=by rw [←Nat.cast_pow,Nat.floor_natCast]
  rw [hfloor] at hh
  have hmul: (1/2:ℝ)*((r:ℝ)^2/Real.log ((r:ℝ)^2))<Nat.primeCounting (r^2):=
    (lt_div_iff₀ (by positivity)).mp hh
  have hbound:(r:ℝ)≤(1/2:ℝ)*((r:ℝ)^2/Real.log ((r:ℝ)^2)):=by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hlogp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hl hrp.le]
  exact_mod_cast hbound.trans hmul.le
#print axioms eventually_prime_count_quadratic
end Erdos287
