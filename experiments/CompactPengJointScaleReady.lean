import CompactPengJointScaleSmall
import CompactPengNormalizedPoleIdentity
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1500000
/-- The actual normalized joint integral bound with every scalar threshold
except the upper/lower small-prime cutoff derived from the reduced scale. -/
theorem compact_actual_joint_integral_reduced {k n D y : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (m : ℕ) (hk : 26 ≤ k) (hn : 1 ≤ n) (hnk : n ≤ k)
    (hm : 60*k+60 ≤ m) (hD : 0 < D) (hDb : D ≤ 2^(k^10))
    {N : ℝ} (hscale : ((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ) ≤ N)
    (hy : 2 ≤ y) (hylog : 80 ≤ Real.log y) (hyupper : Real.log y ≤ (Real.log N)^(1/3 : ℝ))
    (f : Fin k → Fin k → ℝ → ℂ) (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ)
    (hf : ∀ i j, Continuous (f i j)) (h : ∀ i j s, (1+|s|)^m*‖f i j s‖ ≤ (2:ℝ)^(k^3))
    (hg : Continuous g) (hb : ∀ s, 4*((1+|s|)^m*‖g s‖) ≤ (2:ℝ)^(k^3)) :
    ‖(∫ z, compactJointEulerIntegrand e (2^(2*k^6)) D y N f A g z) -
       ∫ z, compactJointPoleIntegrand e N f A g z‖ ≤ (1/10000000000:ℝ)/(k:ℝ)^(4*k) := by
  have hv : 4096≤Real.log N:= by
    calc
      (4096:ℝ) = 2^12 := by norm_num
      _ ≤ 2^1000 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ Real.log N := compact_peng_log_ge_thousand k N (by omega) hscale
  have hpos:0<N:=lt_of_lt_of_le (by positivity) hscale
  have hN : 1<N := (Real.log_pos_iff hpos.le).mp (by linarith : 0<Real.log N)
  have hU : 100*k^2≤2^(2*k^6):=by
    have h100:100≤k^2:=(by norm_num : 100≤26^2).trans (Nat.pow_le_pow_left hk _)
    calc
      _≤k^2*k^2:=Nat.mul_le_mul_right _ h100
      _=k^4:=by ring
      _≤k^6:=Nat.pow_le_pow_right (by omega) (by decide)
      _≤2^(k^6):=Nat.lt_two_pow_self.le
      _≤2^(2*k^6):=Nat.pow_le_pow_right (by decide) (by omega)
  have hUn : 100*n^2≤2^(2*k^6):=(Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hnk 2)).trans hU
  have hUlog : 6≤Real.log (((2:ℕ)^(2*k^6):ℕ):ℝ):=by
    push_cast
    rw [Real.log_pow]
    have hlog:1/2≤Real.log 2:=by linarith [Real.log_two_gt_d9]
    have hkNat:6≤k^6:=(by norm_num : 6≤26^6).trans (Nat.pow_le_pow_left hk _)
    have hkReal:(6:ℝ)≤(k:ℝ)^6:=by exact_mod_cast hkNat
    push_cast
    nlinarith [mul_nonneg (show 0≤(k:ℝ)^6-6 by linarith) (show 0≤Real.log 2-1/2 by linarith)]
  obtain ⟨hz,hp,hs⟩:=compact_peng_joint_small_at_scale hk hnk hD hDb hv hscale
  exact compact_actual_joint_integral_at_scale_no_integrability e m hk hn hnk hm hU hUn hUlog hD hDb hN hv hscale hy hylog hyupper hz hp hs f A g hf h hg hb
#print axioms compact_actual_joint_integral_reduced
end
end Erdos287.CompactPole
