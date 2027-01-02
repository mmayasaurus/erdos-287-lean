import CompactPengSingleIntegralError
import CompactPengJointScaleReady
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1500000
theorem compact_single_integral_reduced {k n D:ℕ} (e:(Fin 1⊕Fin n)≃Fin k) (hn:1≤n) (m:ℕ) (hk:26≤k) (hm:60*k+60≤m)
    (hD:0<D) (hDb:D≤2^(k^10)) {N:ℝ}
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k))
    (hf:∀ i j,Continuous (f i j)) (h:∀ i j s,(1+|s|)^m*‖f i j s‖≤(2:ℝ)^(k^3)):
    ‖(∫ z,compactSingleEulerIntegrand e (2^(2*k^6)) D N f A z)-∫ z,compactSinglePoleIntegrand e N f A z‖≤
      (1/10000000000:ℝ)/(k:ℝ)^(4*k):=by
  have hv:4096≤Real.log N:=by
    calc
      (4096:ℝ)=2^12:=by norm_num
      _≤2^1000:=pow_le_pow_right₀ (by norm_num) (by omega)
      _≤_:=compact_peng_log_ge_thousand k N (by omega) hscale
  have hpos:0<N:=lt_of_lt_of_le (by positivity) hscale
  have hN:1<N:=(Real.log_pos_iff hpos.le).mp (by linarith:0<Real.log N)
  have hU:100*k^2≤2^(2*k^6):=by
    have h100:100≤k^2:=(by norm_num:100≤26^2).trans (Nat.pow_le_pow_left hk _)
    calc
      _≤k^2*k^2:=Nat.mul_le_mul_right _ h100
      _=k^4:=by ring
      _≤k^6:=Nat.pow_le_pow_right (by omega) (by decide)
      _≤2^(k^6):=Nat.lt_two_pow_self.le
      _≤2^(2*k^6):=Nat.pow_le_pow_right (by decide) (by omega)
  have hUlog:6≤Real.log (((2:ℕ)^(2*k^6):ℕ):ℝ):=by
    push_cast
    rw [Real.log_pow]
    have hlog:1/2≤Real.log 2:=by linarith [Real.log_two_gt_d9]
    have hkNat:6≤k^6:=(by norm_num:6≤26^6).trans (Nat.pow_le_pow_left hk _)
    have hkReal:(6:ℝ)≤(k:ℝ)^6:=by exact_mod_cast hkNat
    push_cast
    nlinarith [mul_nonneg (show 0≤(k:ℝ)^6-6 by linarith) (show 0≤Real.log 2-1/2 by linarith)]
  obtain ⟨hz,hp,hs⟩:=compact_peng_joint_small_at_scale hk (n:=k) le_rfl hD hDb hv hscale
  have herror:=compact_single_integral_error e hn m hk hm hU hUlog hD hN hv hz hp f A hf h (compact_frozen_presieve_norm _ _)
  apply herror.trans
  apply compact_peng_small_joint_euler_join k N D _ hk (by exact_mod_cast hD) (by exact_mod_cast hDb) hscale
  have hA:0≤(((2:ℝ)^(2*k^6))⁻¹+(1+Real.log ((2:ℝ)^(2*k^6))+Real.log D)*(Real.log N)^(-(2/3:ℝ))):=by
    have hDlog:=Real.log_natCast_nonneg D
    have hUlog:=Real.log_nonneg (one_le_pow₀ (by norm_num:1≤(2:ℝ)) (n:=2*k^6))
    positivity
  have hcoef:1000*(k:ℝ)^2*(2:ℝ)^(k^5)≤10000*(k:ℝ)^2*(2:ℝ)^(k^5+2*k^3):=by gcongr <;> norm_num
  have hhigh:(2:ℝ)^(k^5+12*k+4)+(2:ℝ)^(k^5)≤(2:ℝ)^(k^5+2*k^3+12*k+4)+(2:ℝ)^(k^5+2*k^3):=by
    apply add_le_add <;> apply pow_le_pow_right₀ (by norm_num) <;> omega
  push_cast
  have h1:=mul_le_mul_of_nonneg_right hcoef hA
  have h2:=mul_le_mul_of_nonneg_right hhigh (inv_nonneg.mpr (by linarith:0≤Real.log N))
  have hp:=mul_nonneg (show 0≤10000*(k:ℝ)^2*(2:ℝ)^(k^5+2*k^3) by positivity) (show 0≤(Real.log N)^(-(1/3:ℝ)) by positivity)
  nlinarith only [h1,h2,hp]
#print axioms compact_single_integral_reduced
end
end Erdos287.CompactPole
