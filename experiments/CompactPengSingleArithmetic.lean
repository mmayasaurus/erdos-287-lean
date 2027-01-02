import CompactPengZeroReference
namespace Erdos287.CompactPole
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

/-- The actual pre-sieve and affine coefficient scale budgets needed
by the logarithmic one-prime moment. -/
theorem compact_peng_actual_arithmetic_scales (k D:ℕ) (x:ℝ)
    (hk:10^6≤k) (hD:0<D) (hDb:D≤2^(k^10))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    (compactPreSieveModulus (2^(2*k^6)) D:ℝ)≤x^(1/1000:ℝ) ∧
    41*(D:ℝ)≤x^(1/1000:ℝ) ∧
    (40000000000000:ℝ)≤x^(1/1000:ℝ) := by
  let W:ℝ:=compactPreSieveModulus (2^(2*k^6)) D
  let v:=Real.log x
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hD0:0<(D:ℝ):=by exact_mod_cast hD
  have hD1:1≤(D:ℝ):=by exact_mod_cast (show 1≤D by omega)
  have hW1:1≤W:=by dsimp [W];exact_mod_cast (show 1≤compactPreSieveModulus (2^(2*k^6)) D from compact_preSieve_pos _ _)
  have hW0:0<W:=by linarith only [hW1]
  have hDb' : (D:ℝ)≤(2:ℝ)^(k^10):=by exact_mod_cast hDb
  have hWb : W≤(D:ℝ)*(4:ℝ)^(2^(2*k^6):ℕ):=by dsimp [W];exact_mod_cast compact_preSieve_le (2^(2*k^6)) D hD
  have hk1:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
  let C:=Real.log ((10:ℝ)^100*D*W*k)
  have hC:=compact_peng_presieve_log k (D:ℝ) W (by omega) hD0 hW0 hDb' hWb
  have hscale:=compact_peng_scale_from_M k C 0 x (by omega) hC (by positivity) hx
  have hv:1≤v:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans (compact_peng_log_ge_thousand k x (by omega) hx)
  have hC0:0≤C:=by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hD1) hW1) hk1
  have hL:0≤Real.log (2+v):=Real.log_nonneg (by linarith only [hv])
  have hcoef:1≤(2:ℝ)^(k^8+4):=one_le_pow₀ (by norm_num)
  have hc:C≤v^(1/1000:ℝ):=by
    calc
      _≤C+0+Real.log (2+v):=by linarith only [hL]
      _≤(2:ℝ)^(k^8+4)*(C+0+Real.log (2+v)):=
        le_mul_of_one_le_left (by linarith only [hC0,hL]) hcoef
      _≤_:=hscale
  have hvbig:=compact_peng_log_ge_thousand k x (by omega) hx
  have hroot:1000≤v^(999/1000:ℝ):=by
    have h:=Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)^1000) hvbig (by norm_num:0≤(999/1000:ℝ))
    rw [←Real.rpow_natCast (2:ℝ) 1000,←Real.rpow_mul (by norm_num:0≤(2:ℝ))] at h
    norm_num only [Nat.cast_ofNat] at h
    have hbig:(2:ℝ)^999≤v^(999/1000:ℝ):=by norm_num at h ⊢;exact h
    exact (by norm_num:(1000:ℝ)≤2^999).trans hbig
  have hv0:0<v:=by linarith only [hv]
  have hm:=mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hv0.le (1/1000:ℝ))
  rw [←Real.rpow_add hv0,show (999/1000:ℝ)+1/1000=1 by norm_num,Real.rpow_one] at hm
  have hfixed:(10:ℝ)^100*D*W*k≤x^(1/1000:ℝ):=by
    apply Real.le_rpow_of_log_le hx0
    change C≤(1/1000:ℝ)*v
    linarith only [hc,hm]
  have hW:W≤(10:ℝ)^100*D*W*k:=by
    have hA:1≤(10:ℝ)^100*D:=one_le_mul_of_one_le_of_one_le (by norm_num) hD1
    exact ((le_mul_of_one_le_left hW0.le hA).trans
      (le_mul_of_one_le_right (by positivity) hk1))
  have hD':41*(D:ℝ)≤(10:ℝ)^100*D*W*k:=by
    calc
      _≤(10:ℝ)^100*D:=mul_le_mul_of_nonneg_right (by norm_num) hD0.le
      _≤_:=((le_mul_of_one_le_right (by positivity) hW1).trans (le_mul_of_one_le_right (by positivity) hk1))
  have hC':(40000000000000:ℝ)≤(10:ℝ)^100*D*W*k:=by
    calc
      _≤(10:ℝ)^100:=by norm_num
      _≤(10:ℝ)^100*D:=le_mul_of_one_le_right (by positivity) hD1
      _≤_:=((le_mul_of_one_le_right (by positivity) hW1).trans (le_mul_of_one_le_right (by positivity) hk1))
  exact ⟨hW.trans hfixed,hD'.trans hfixed,hC'.trans hfixed⟩
#print axioms compact_peng_actual_arithmetic_scales
end Erdos287.CompactPole
