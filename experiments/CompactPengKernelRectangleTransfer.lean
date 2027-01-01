import CompactPengKernelProductDensity
import CompactPengKernelDensityLaw
import CompactPengKernelMeasureRetentionPow
import Mathlib.Tactic
open MeasureTheory Set
open scoped Interval ENNReal BigOperators
namespace Erdos287.CompactPole
noncomputable def precDensity (k x:ℝ) : ℝ := (1-k⁻¹)⁻¹ * x^(-2:ℤ)

private theorem precDensity_nonneg (k:ℝ) (hk:1<k) (x:ℝ) :
    0≤precDensity k x := by
  have hk0:0<k:=by linarith
  have hi:k⁻¹<1:=(inv_lt_one₀ hk0).2 hk
  unfold precDensity
  exact mul_nonneg (inv_nonneg.mpr (by linarith)) (by
    rw [zpow_neg]; norm_num; positivity)

theorem kernel_pi_density (m:ℕ) (k:ℝ) (hk:1<k) :
    Measure.pi (fun _:Fin m=>kernelLaw k) =
      (Measure.pi (fun _:Fin m=>volume.restrict (Ioc 1 k))).withDensity
        (fun x=>ENNReal.ofReal (∏ i:Fin m,precDensity k (x i))) := by
  have h0:(0:ℝ)∉[[1,k]]:=by rw [uIcc_of_le hk.le];simp
  have hi:IntervalIntegrable (fun x:ℝ=>x^(-2:ℤ)) volume 1 k:=
    intervalIntegral.intervalIntegrable_zpow (Or.inr h0)
  have hi':Integrable (fun x=>precDensity k x) (volume.restrict (Ioc 1 k)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hk.le).mp hi).const_mul _
  unfold kernelLaw
  exact pi_with_real_density (fun _:Fin m=>volume.restrict (Ioc 1 k))
    (fun _=>precDensity k) (fun _=>hi') (fun _=>precDensity_nonneg k hk)

theorem kernel_pi_integral_transfer (m:ℕ) (k:ℝ) (hk:1<k) (F:(Fin m→ℝ)→ℝ) :
    (∫ x,F x ∂Measure.pi (fun _:Fin m=>kernelLaw k)) =
      ((1-k⁻¹)⁻¹)^m *
        (∫ x,F x*(∏ i:Fin m,(x i)^(-2:ℤ)) ∂Measure.pi (fun _:Fin m=>volume.restrict (Ioc 1 k))) := by
  rw [kernel_pi_density m k hk,
    integral_withDensity_eq_integral_toReal_smul (by unfold precDensity;fun_prop)
      (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) F,
    ←integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hnon : 0≤∏ i:Fin m,precDensity k (x i) :=
    Finset.prod_nonneg (fun i _=>precDensity_nonneg k hk _)
  dsimp
  rw [ENNReal.toReal_ofReal hnon]
  unfold precDensity
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

theorem kernel_rectangle_lower (m n:ℕ) (u:ℝ→ℝ) (δ:ℝ)
    (hn:0<n) (hm:m≤n+1) (hd:0<δ) (hlog:800<Real.log (n+1:ℝ))
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (hu0:∀ t≤0,u t=1) (hu1:∀ t≥1,u t=0) :
    (1-39204/(Real.log (n+1:ℝ))^2)*(1-(n+1:ℝ)⁻¹)^m ≤
      ∫ x, (tensorPartition (n:=n) u (fun i=>x i-1)
          ((99/100)*δ/((n+1:ℝ)*Real.log (n+1:ℝ))) δ)^2 *
          (∏ i:Fin m,(x i)^(-2:ℤ)) ∂Measure.pi (fun _:Fin m=>volume.restrict (Ioc (1:ℝ) (n+1:ℝ))) := by
  let k:ℝ := n+1
  have hk:1<k:=by dsimp [k]; exact_mod_cast (show 1<n+1 by omega)
  have hk0:0<k:=by linarith
  have hi:k⁻¹<1:=(inv_lt_one₀ hk0).2 hk
  have ha:0<1-k⁻¹:=by linarith
  have hR := kernel_tensor_prob_retention_pow 2 m n u δ hn hm hd hlog hu h0 h1 hu0 hu1
  rw [kernel_pi_integral_transfer m k hk] at hR
  have hS := mul_le_mul_of_nonneg_right hR (pow_nonneg ha.le m)
  have hcancel : ((1-k⁻¹)⁻¹)^m * (1-k⁻¹)^m=1 := by
    rw [←mul_pow,inv_mul_cancel₀ ha.ne',one_pow]
  rw [mul_comm (((1-k⁻¹)⁻¹)^m) _,mul_assoc,hcancel,mul_one] at hS
  simpa [k] using hS

#print axioms kernel_rectangle_lower
#print axioms kernel_pi_density
#print axioms kernel_pi_integral_transfer
end Erdos287.CompactPole
