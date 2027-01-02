import CompactPengLogMomentSandwich
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option exponentiation.threshold 100000
noncomputable def compactRhoCutoff (x:ℝ) : ℕ := ⌊Real.exp ((Real.log x)^(1/3:ℝ))⌋₊

/-- A direct elementary floor-log bound, as in Peng's Selberg/Threshold.lean. -/
private theorem compact_log_floor_lower {x:ℝ} (hx:0<x) (hlog:2≤Real.log x) :
    Real.log x-1≤Real.log (⌊x⌋₊:ℝ) := by
  have hx2:2≤x:=by linarith [Real.log_le_sub_one_of_pos hx]
  have hf1:(1:ℝ)≤⌊x⌋₊:=by exact_mod_cast (Nat.floor_pos.mpr (by linarith:1≤x))
  have hxf:x≤2*(⌊x⌋₊:ℝ):=by have :=Nat.lt_floor_add_one x;linarith
  have hl:=Real.log_le_log hx hxf
  rw [Real.log_mul (by norm_num) (by linarith: (⌊x⌋₊:ℝ)≠0)] at hl
  have h2:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  linarith

/-- At the reduced quarter-scale the actual pre-sieve cutoff lies below
the secondary small-prime cutoff, whose logarithm is between 80 and the
cube root of log x. -/
theorem compact_peng_rho_cutoff (k:ℕ) (x:ℝ) (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    2≤compactRhoCutoff x ∧ 80≤Real.log (compactRhoCutoff x:ℝ) ∧
    Real.log (compactRhoCutoff x:ℝ)≤(Real.log x)^(1/3:ℝ) ∧
    2^(2*k^6)≤compactRhoCutoff x := by
  let v:=Real.log x
  let H:=v^(1/3:ℝ)
  have hvbig:=compact_peng_log_ge_thousand k x (by omega) hx
  have hv:1≤v:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hvbig
  have hv0:0≤v:=by linarith only [hv]
  have hH0:0≤H:=by dsimp [H];positivity
  have hc:H^3=v:=by dsimp [H];rw [←Real.rpow_mul_natCast hv0];norm_num
  have h100:100≤H:=by
    apply (pow_le_pow_iff_left₀ (by norm_num:0≤(100:ℝ)) hH0 (by decide:3≠0)).mp
    rw [hc]
    exact (by norm_num:(100:ℝ)^3≤2^1000).trans hvbig
  have hfloor:=compact_log_floor_lower (Real.exp_pos H) (by rw [Real.log_exp];linarith only [h100])
  rw [Real.log_exp] at hfloor
  change H-1≤Real.log (compactRhoCutoff x:ℝ) at hfloor
  have h80:80≤Real.log (compactRhoCutoff x:ℝ):=by linarith
  have hy2:2≤compactRhoCutoff x:=by
    have hl:=Real.log_le_self (Nat.cast_nonneg (compactRhoCutoff x))
    exact_mod_cast (show (2:ℝ)≤compactRhoCutoff x by linarith only [hl,h80])
  have hf:(compactRhoCutoff x:ℝ)≤Real.exp H:=Nat.floor_le (Real.exp_pos H).le
  have hl:=Real.log_le_log (by exact_mod_cast (show 0<compactRhoCutoff x by omega):0<(compactRhoCutoff x:ℝ)) hf
  rw [Real.log_exp] at hl
  have hk6:k^6≤k^8:=Nat.pow_le_pow_right (by omega) (by norm_num)
  have hp:0<k^8:=by positivity
  have hlarge:(2:ℝ)^(6*k^6)≤v:=
    (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by omega:6*k^6≤1024*k^8-3)).trans
      (compact_peng_log_lower k x (by omega) hx)
  have hu:((2^(2*k^6):ℕ):ℝ)^3≤v:=by
    push_cast
    rw [←pow_mul]
    convert hlarge using 2 <;> ring
  have hUH:((2^(2*k^6):ℕ):ℝ)≤H:=
    (pow_le_pow_iff_left₀ (by positivity) hH0 (by decide:3≠0)).mp (by rw [hc];exact hu)
  refine ⟨hy2,h80,hl,?_⟩
  apply Nat.le_floor
  exact hUH.trans (by have h:=Real.add_one_le_exp H;linarith)

/-- The pre-sieved product inverse estimate from Mertens reduces to the
normalization's five extra logarithmic powers. The Mertens inequality is
the explicitly marked input, not claimed here. -/
theorem compact_peng_small_product_payment (k:ℕ) (x P:ℝ)
    (hk:26≤k) (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hP:P≤6*Real.log (compactRhoCutoff x:ℝ)) :
    P≤(2+Real.log x)^4 ∧ P≤(Real.log x)^5 := by
  have hvbig:=compact_peng_log_ge_thousand k x (by omega) hx
  have hv:(16:ℝ)≤Real.log x:=(by norm_num: (16:ℝ)≤2^1000).trans hvbig
  have hv1:1≤Real.log x:=by linarith only [hv]
  have hH:(Real.log x)^(1/3:ℝ)≤Real.log x:=
    (Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num: (1/3:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have hp:P≤6*Real.log x:=hP.trans (mul_le_mul_of_nonneg_left ((compact_peng_rho_cutoff k x hk hx).2.2.1.trans hH) (by norm_num))
  have hlin:(6:ℝ)*Real.log x≤(2+Real.log x)^2:=by nlinarith [sq_nonneg (Real.log x-1)]
  have h4:P≤(2+Real.log x)^4:=(hp.trans hlin).trans (pow_le_pow_right₀ (by linarith only [hv]) (by decide:2≤4))
  refine ⟨h4,h4.trans ?_⟩
  calc
    _≤(2*Real.log x)^4:=pow_le_pow_left₀ (by linarith only [hv]) (by linarith only [hv]) _
    _=16*(Real.log x)^4:=by ring
    _≤Real.log x*(Real.log x)^4:=mul_le_mul_of_nonneg_right hv (by positivity)
    _=_:=by ring
#print axioms compact_peng_rho_cutoff
#print axioms compact_peng_small_product_payment
end Erdos287.CompactPole
