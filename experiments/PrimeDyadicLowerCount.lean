import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
open Filter Asymptotics
open scoped Topology
namespace Erdos287

/-- A dyadic half interval contains more than H^(1/2) primes at
large scales, a loose consequence of PNT sufficient for collisions. -/
theorem eventually_prime_half_interval_count :
    ∀ᶠ H:ℕ in atTop,
      (H:ℝ)^(1/2:ℝ) ≤ ((Nat.primeCounting H:ℝ)-(Nat.primeCounting (H/2):ℝ)) := by
  have hpos:∀ᶠ x:ℝ in atTop,(x/Real.log x)≠0:=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact ne_of_gt (div_pos (by linarith) (Real.log_pos hx))
  have hlim:Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)/(x/Real.log x)) atTop (𝓝 1):=
    (isEquivalent_iff_tendsto_one hpos).mp Nat.isEquivalent_primeCounting
  have hlo:=hlim.eventually (lt_mem_nhds (show (9/10:ℝ)<1 by norm_num))
  have hhi:=hlim.eventually (gt_mem_nhds (show (1:ℝ)<11/10 by norm_num))
  have htop1:Tendsto (fun H:ℕ=>(H:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have htop2:Tendsto (fun H:ℕ=>(H:ℝ)/2) atTop atTop:=htop1.atTop_div_const (by norm_num)
  have hlog:∀ᶠ x:ℝ in atTop, ‖Real.log x‖≤(1/10:ℝ)*‖x^(1/2:ℝ)‖:=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound (by norm_num)
  filter_upwards [htop1.eventually hlo,htop2.eventually hhi,htop1.eventually hlog,
    eventually_gt_atTop (32:ℕ)] with H h1 h2 h3 hH
  have hHr:(32:ℝ)<H:=by exact_mod_cast hH
  have hposH:(0:ℝ)<H:=by positivity
  have hl:0<Real.log (H:ℝ):=Real.log_pos (by linarith)
  have hl2:0<Real.log ((H:ℝ)/2):=Real.log_pos (by linarith)
  rw [Nat.floor_natCast] at h1
  have hfloor:⌊(H:ℝ)/2⌋₊=H/2:=by
    change ⌊(H:ℝ)/(2:ℕ)⌋₊=H/2
    rw [Nat.floor_div_natCast]
    simp
  rw [hfloor] at h2
  have hlo' : (9/10:ℝ)*((H:ℝ)/Real.log H)<Nat.primeCounting H:=
    (lt_div_iff₀ (by positivity)).mp h1
  have hhi' : (Nat.primeCounting (H/2):ℝ)<(11/10:ℝ)*(((H:ℝ)/2)/Real.log ((H:ℝ)/2)):=
    (div_lt_iff₀ (by positivity)).mp h2
  have hlogratio: (4/5:ℝ)*Real.log H≤Real.log ((H:ℝ)/2):=by
    rw [Real.log_div (by positivity) (by norm_num)]
    have hlog32: Real.log 32 < Real.log (H:ℝ):=Real.log_lt_log (by norm_num) hHr
    rw [show (32:ℝ)=2^5 by norm_num,Real.log_pow] at hlog32
    norm_num at hlog32
    linarith
  have hu : (11/10:ℝ)*(((H:ℝ)/2)/Real.log ((H:ℝ)/2))≤(7/10:ℝ)*((H:ℝ)/Real.log H):=by
    rw [←mul_div_assoc]
    rw [←mul_div_assoc (7/10:ℝ) (H:ℝ) (Real.log H)]
    apply (div_le_div_iff₀ hl2 hl).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlogratio hposH.le]
  have hroot :(H:ℝ)^(1/2:ℝ)≥0:=by positivity
  rw [Real.norm_of_nonneg hl.le,Real.norm_of_nonneg hroot] at h3
  have he : (H:ℝ)^(1/2:ℝ)*(H:ℝ)^(1/2:ℝ)=H:=by
    rw [←Real.rpow_add hposH];norm_num
  have hsm:(H:ℝ)^(1/2:ℝ)≤(1/5:ℝ)*((H:ℝ)/Real.log H):=by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hl).2
    nlinarith [mul_le_mul_of_nonneg_left h3 hroot]
  linarith
#print axioms eventually_prime_half_interval_count
end Erdos287
