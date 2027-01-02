import CompactPengActualJointCombined
import CompactPengActualJointScale
import CompactPengJointConcreteNormalize
import CompactPengJointPoleIntegrable
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1500000
theorem compact_actual_joint_integral_at_scale_no_integrability {k n D y : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (m : ℕ) (hk : 26 ≤ k) (hn : 1 ≤ n) (hnk : n ≤ k)
    (hm : 60*k+60 ≤ m)
    (hU : 100*k^2 ≤ 2^(2*k^6)) (hUn : 100*n^2 ≤ 2^(2*k^6))
    (hUlog : 6 ≤ Real.log (((2:ℕ)^(2*k^6):ℕ):ℝ)) (hD : 0 < D) (hDb : D ≤ 2^(k^10))
    {N : ℝ} (hN : 1 < N) (hv : 4096 ≤ Real.log N)
    (hscale : ((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ) ≤ N)
    (hy : 2 ≤ y) (hylog : 80 ≤ Real.log y) (hyupper : Real.log y ≤ (Real.log N)^(1/3 : ℝ))
    (hsmallZ : 100*(n:ℝ)*(Real.log N)^(-(2/3 : ℝ)) ≤ 1)
    (hsmallP : 16*(n:ℝ)*(2*Real.log (((2:ℕ)^(2*k^6):ℕ):ℝ)+Real.log D)*(Real.log N)^(-(2/3 : ℝ)) ≤ 1)
    (hsmall : 10000*(k:ℝ)^2*((((2:ℕ)^(2*k^6):ℕ):ℝ)⁻¹ +
      (1+Real.log (((2:ℕ)^(2*k^6):ℕ):ℝ)+Real.log D)*(Real.log N)^(-(2/3:ℝ)) + (Real.log N)^(-(1/3:ℝ))) ≤ 1/4)
    (f : Fin k → Fin k → ℝ → ℂ) (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ)
    (hf : ∀ i j, Continuous (f i j)) (h : ∀ i j s, (1+|s|)^m*‖f i j s‖ ≤ (2:ℝ)^(k^3))
    (hg : Continuous g) (hb : ∀ s, 4*((1+|s|)^m*‖g s‖) ≤ (2:ℝ)^(k^3))
    :
    ‖(∫ z, compactJointEulerIntegrand e (2^(2*k^6)) D y N f A g z) -
       ∫ z, compactJointPoleIntegrand e N f A g z‖ ≤ (1/10000000000:ℝ)/(k:ℝ)^(4*k) := by

  obtain ⟨_,hPinv,hFrozen⟩ := compact_joint_concrete_normalization (U:=2^(2*k^6)) (D:=D) hy hylog (by linarith : 1≤Real.log N) hyupper
  have hF := compact_joint_euler_integrable e m hnk hk (by omega) f A g hf h hg hb hN (by linarith) hPinv hFrozen
  have hG := compact_joint_pole_integrable e m hk (by omega) f A g hf h hg hb hN
  exact compact_actual_joint_integral_at_scale e m hk hn hnk hm hU hUn hUlog hD hDb hN hv hscale hy hylog hyupper hsmallZ hsmallP hsmall f A g hf h hg hb hF hG
#print axioms compact_actual_joint_integral_at_scale_no_integrability
end
end Erdos287.CompactPole
