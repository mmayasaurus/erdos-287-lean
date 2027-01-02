import CompactPengActualPresieve
import CompactPengActualBlockPayment
namespace Erdos287.CompactPole
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
attribute [local irreducible] compactRootPrefactor

/-- Dominate the actual zero-moment prefactor by the already paid
root prefactor. This combines the fixed and logarithmic losses in
Peng's Moments145/Analytic/ZeroFinite.lean at the reduced scale. -/
theorem compact_peng_zero_fixed_loss (k D:ℕ) (x:ℝ)
    (hk:10^6≤k) (hD:0<D) (hDb:D≤2^(k^10))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    (1000000000:ℝ)*(compactPreSieveModulus (2^(2*k^6)) D:ℝ)*
      (k:ℝ)^(4*k)*(Real.log x)^k≤x^(1/500:ℝ) := by
  let W:ℝ:=compactPreSieveModulus (2^(2*k^6)) D
  let v:=Real.log x
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hvbig:=compact_peng_log_ge_thousand k x (by omega) hx
  have hv:1≤v:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hvbig
  have hv0:0<v:=by linarith only [hv]
  have hD1:1≤(D:ℝ):=by exact_mod_cast (show 1≤D by omega)
  have hW1:1≤W:=by dsimp [W]; exact_mod_cast (show 1≤compactPreSieveModulus (2^(2*k^6)) D from compact_preSieve_pos _ _)
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hDb' : (D:ℝ)≤(2:ℝ)^(k^10):=by exact_mod_cast hDb
  have hWb : W≤(D:ℝ)*(4:ℝ)^(2^(2*k^6):ℕ):=by
    dsimp [W]; exact_mod_cast compact_preSieve_le (2^(2*k^6)) D hD
  have hP:=compact_peng_root_prefactor_log k (D:ℝ) W x hk hD1 hW1 hDb' hWb hx
  have h100:1≤100*v:=by linarith only [hv]
  have hpoly:1≤(100*v)^(4*10^18:ℕ):=one_le_pow₀ h100
  have hmul:(1000000000:ℝ)*W*(k:ℝ)^(4*k)*v^k≤compactRootPrefactor k (D:ℝ) W v:=by
    unfold compactRootPrefactor
    rw [pow_succ v k]
    have hc:(1000000000:ℝ)≤400000000000*D:=by linarith only [hD1]
    have ht:1≤v*(100*v)^(4*10^18:ℕ):=one_le_mul_of_one_le_of_one_le hv hpoly
    calc
      _≤(400000000000*D)*W*(k:ℝ)^(4*k)*v^k:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (by linarith only [hW1])) (by positivity)) (by positivity)
      _= (400000000000*D)*W*(k:ℝ)^(4*k)*v^k*1:=by ring
      _≤ (400000000000*D)*W*(k:ℝ)^(4*k)*v^k*(v*(100*v)^(4*10^18:ℕ)):=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _=_:=by ring
  have hlogs:Real.log ((1000000000:ℝ)*W*(k:ℝ)^(4*k)*v^k)≤v^(1/1000:ℝ):=
    (Real.log_le_log (by positivity) hmul).trans hP
  have hlarge:500≤v^(999/1000:ℝ):=by
    have ht:(2:ℝ)^1000≤v:=hvbig
    have h:=Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)^1000) ht (by norm_num:0≤(999/1000:ℝ))
    rw [←Real.rpow_natCast (2:ℝ) 1000,←Real.rpow_mul (by norm_num:0≤(2:ℝ))] at h
    norm_num only [Nat.cast_ofNat] at h
    have hbig:(2:ℝ)^999≤v^(999/1000:ℝ):=by norm_num at h ⊢; exact h
    exact (by norm_num: (500:ℝ)≤2^999).trans hbig
  have hm:=mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hv0.le (1/1000:ℝ))
  rw [←Real.rpow_add hv0] at hm
  have he:(999/1000:ℝ)+1/1000=1:=by norm_num
  rw [he,Real.rpow_one] at hm
  apply Real.le_rpow_of_log_le hx0
  change _≤(1/500:ℝ)*v
  linarith only [hlogs,hm]

theorem compact_peng_zero_rounding_payment (k D:ℕ) (x L I Z:ℝ)
    (hk:10^6≤k) (hD:0<D) (hDb:D≤2^(k^10))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hL:x/1000≤L) (hZ:0<Z)
    (hZb:Z≤(compactPreSieveModulus (2^(2*k^6)) D:ℝ)*(Real.log x)^k)
    (hI:1/(k:ℝ)^(4*k)≤I) :
    x^(1/100:ℝ)≤(1/1000000:ℝ)*(L*I/Z) := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hx1:1≤x:=by linarith only [compact_peng_inner_ge k x (by omega) hx]
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hv0:0<Real.log x:=Real.log_pos (by linarith only [compact_peng_inner_ge k x (by omega) hx])
  have hI':1≤(k:ℝ)^(4*k)*I:=by
    simpa only [mul_comm] using (div_le_iff₀ (pow_pos hk0 _)).mp hI
  have hIp:0<I:=(by positivity : 0<1/(k:ℝ)^(4*k)).trans_le hI
  have hf:=compact_peng_zero_fixed_loss k D x hk hD hDb hx
  have hp:x^(1/100:ℝ)*x^(1/500:ℝ)≤x:=by
    rw [←Real.rpow_add hx0]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x)
  have hb: x^(1/100:ℝ)*Z*(k:ℝ)^(4*k)≤L/1000000:=by
    have hm:=mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hx0.le (1/100:ℝ))
    have hz:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZb (Real.rpow_nonneg hx0.le (1/100:ℝ))) (pow_nonneg hk0.le (4*k))
    nlinarith only [hm,hp,hz,hL]
  have hr:x^(1/100:ℝ)*Z≤L*I/1000000:=by
    have hm:=mul_le_mul_of_nonneg_left hI' (mul_nonneg (Real.rpow_nonneg hx0.le (1/100:ℝ)) hZ.le)
    have hb':=mul_le_mul_of_nonneg_right hb hIp.le
    nlinarith only [hm,hb']
  calc
    _≤(L*I/1000000)/Z:=(le_div_iff₀ hZ).2 hr
    _=_:=by ring
#print axioms compact_peng_zero_fixed_loss
#print axioms compact_peng_zero_rounding_payment
end Erdos287.CompactPole
