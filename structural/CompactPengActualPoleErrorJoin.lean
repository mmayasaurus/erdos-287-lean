import CompactPengActualPoleMoment
import CompactPengJointScaleReady
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
set_option maxHeartbeats 1000000
/-- Combine the actual pole moment evaluation with the full low/high
frequency bound. No separate hypothesis about the integral's value. -/
theorem compact_actual_moment_error (n D y:ℕ) (hn:24≤n)
    (hD:0<D) (hDb:D≤2^((n+2)^10)) {N:ℝ} (hN:1<N)
    (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (hy:2≤y) (hylog:80≤Real.log y) (hyupper:Real.log y≤(Real.log N)^(1/3:ℝ))
    (u:ℝ→ℝ) (h δ:ℝ) (m:ℕ) (C:ℝ) (g:ℝ→ℂ) (hg:(∫ t,g t)=1)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hu:ContDiff ℝ m u) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hm:60*(n+2)+60≤m) (hC:0≤C)
    (hFourier:∀ (j:Fin (n+2)) w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)) w‖≤C)
    (hf:∀ i j,Continuous (compactJointCellDensity n u h i j))
    (hbound:∀ i j s,(1+|s|)^m*‖compactJointCellDensity n u h i j s‖≤(2:ℝ)^((n+2)^3))
    (hgc:Continuous g) (hgb:∀ s,4*((1+|s|)^m*‖g s‖)≤(2:ℝ)^((n+2)^3)) :
    ‖(∫ z,compactJointEulerIntegrand (compactJointOrder n) (2^(2*(n+2)^6)) D y N (compactJointCellDensity n u h) (compactJointAdmissible n h δ) g z)-
      ((h^(n+4)*fullMoment n 2 (n+1) u h δ:ℝ):ℂ)‖≤(1/10000000000:ℝ)/((n+2:ℝ)^(4*(n+2))) :=by
  have hK:=compact_actual_joint_integral_reduced (compactJointOrder n) m (by omega) (by omega) (by omega) hm hD hDb hscale hy hylog hyupper
    (compactJointCellDensity n u h) (compactJointAdmissible n h δ) g hf hbound hgc hgb
  rw [compact_actual_pole_moment n hN u h δ m C g hg hh hcap hu hs he (by omega) hC hFourier] at hK
  simpa only [Nat.cast_add,Nat.cast_ofNat] using hK
#print axioms compact_actual_moment_error
end
end Erdos287.CompactPole
