import CompactPengSafeCellData
import CompactPengGenericGramReady
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin
open scoped FourierTransform
set_option maxHeartbeats 1000000
/-- The actual regularized cutoff cells evaluate the marked joint pole
as a physical Gram integral. The only remaining cell hypothesis is an
explicit raw Fourier envelope. -/
theorem compact_generic_actual_cells_gram {k r n:ℕ} (e:(Fin r⊕Fin n)≃Fin k)
    {N:ℝ} (hN:1<N) (u:ℝ→ℝ) (h b:ℝ) (m:ℕ) (C:ℝ)
    (a c:Fin k→Fin k→ℝ) (A:Finset (Fin k→Fin k))
    (hh:0<h) (hu:ContDiff ℝ m u) (hStart:∀ x≤0,u x=1) (hEnd:∀ x≥1,u x=0)
    (hab:∀ i j,1≤b/h+a i j) (hcb:∀ i j,1≤b/h+c i j) (hm:3≤m) (hC:0≤C)
    (hFourier:∀ i j w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (kernelSafeCell u h (a i j) (c i j)) u h b t:ℝ):ℂ)) w‖≤C) :
    let f:Fin k→Fin k→ℝ→ℂ:=fun i j t=>((kernelSafeCell u h (a i j) (c i j) t:ℝ):ℂ)
    let P:Fin k→Fin k→ℝ→ℂ:=fun i j t=>((kernelExtPrimitive (kernelSafeCell u h (a i j) (c i j)) u h b t:ℝ):ℂ)
    let d:Fin k→Fin k→ℝ→ℂ:=fun i j=>compactPrimitiveMellin (P i j)
    (∫ z:(Fin k→ℝ)×(Fin k→ℝ), (Real.log N:ℂ)^n * compactTensorDensity k d A z.1*compactTensorDensity k d A z.2*
      poleTensor N (fun r=>z.1 (e (.inr r))) (fun r=>z.2 (e (.inr r))))=
      ∫ v:Fin n→ℝ,(∑ j∈A,compactMarginal (fun i=>P (e i) (j (e i))) (fun i=>f (e i) (j (e i))) v)^2
        ∂Measure.pi (fun _:Fin n=>volume.restrict (Ioi (0:ℝ))) :=by
  let f:Fin k→Fin k→ℝ→ℂ:=fun i j t=>((kernelSafeCell u h (a i j) (c i j) t:ℝ):ℂ)
  let P:Fin k→Fin k→ℝ→ℂ:=fun i j t=>((kernelExtPrimitive (kernelSafeCell u h (a i j) (c i j)) u h b t:ℝ):ℂ)
  let d:Fin k→Fin k→ℝ→ℂ:=fun i j=>compactPrimitiveMellin (P i j)
  have hdata (i j:Fin k): (P i j 0=∫ s,d i j s*compactMellinExponential 0 s) ∧
      Integrable (d i j) ∧ Integrable (fun s=>d i j s*compactFrequency s) ∧
      (∀ t>0,f i j t=∫ s,d i j s*compactFrequency s*compactMellinExponential t s) ∧
      Continuous (f i j) ∧ HasCompactSupport (f i j):=
    compact_safe_cell_data u h (a i j) (c i j) b m C hh hu hStart hEnd (hab i j) (hcb i j) hm hC (hFourier i j)
  exact compact_generic_physical_gram_ready e hN d P f A (fun i j=>(hdata i j).1)
    (fun i j=>(hdata i j).2.1) (fun i j=>(hdata i j).2.2.1) (fun i j=>(hdata i j).2.2.2.1)
    (fun i j=>(hdata i j).2.2.2.2.1) (fun i j=>(hdata i j).2.2.2.2.2)
#print axioms compact_generic_actual_cells_gram
end
end Erdos287.CompactPole
