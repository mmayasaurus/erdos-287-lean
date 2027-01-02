import CompactPengZeroGramAlgebra
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000

theorem compact_zero_gram_combine {k:ℕ} (a b:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k))
    (hD:∀ i j,Integrable (fun s=>a i j s*compactFrequency s))
    (hb:∀ i j t,0<t→b i j t=∫ s,a i j s*compactFrequency s*compactMellinExponential t s)
    (hc:∀ i j,Continuous (b i j)) (hs:∀ i j,HasCompactSupport (b i j)):
    (∫ z:((Fin k→ℝ)×(Fin k→ℝ)),compactTensorDensity k a A z.1*compactTensorDensity k a A z.2*
      (∏ i:Fin k,compactFrequency (z.1 i)*compactFrequency (z.2 i)/(compactFrequency (z.1 i)+compactFrequency (z.2 i))))=
    ∫ v:Fin k→ℝ,(∑ j∈A,∏ i,b i (j i) (v i))^2 ∂Measure.pi (fun _:Fin k=>volume.restrict (Ioi (0:ℝ))) :=by
  classical
  let G (j l:Fin k→Fin k):((Fin k→ℝ)×(Fin k→ℝ))→ℂ:=compactZeroCross (fun i=>a i (j i)) (fun i=>a i (l i))
  let B (j l:Fin k→Fin k):Fin k→ℝ → ℂ:=fun i t=>b i (j i) t*b i (l i) t
  let P (j l:Fin k→Fin k) (v:Fin k→ℝ):ℂ:=∏ i,B j l i (v i)
  let μ:=Measure.pi (fun _:Fin k=>volume.restrict (Ioi (0:ℝ)))
  have hG (j l:Fin k→Fin k):Integrable (G j l):=compact_zero_cross_integrable _ _ (fun i=>hD i (j i)) (fun i=>hD i (l i))
  have hB(j l:Fin k→Fin k):Integrable (P j l) μ:=
    Integrable.fintype_prod (fun i=>((hc i (j i)).mul (hc i (l i))).integrable_of_hasCompactSupport (hs i (j i)).mul_right |>.integrableOn)
  have hPair (j l:Fin k→Fin k):(∫ z,G j l z)=∫ v,P j l v ∂μ:=
    compact_zero_cross_integral _ _ _ _ (fun i=>hD i (j i)) (fun i=>hD i (l i)) (fun i=>hb i (j i)) (fun i=>hb i (l i))
  have he:(fun z:((Fin k→ℝ)×(Fin k→ℝ))=>compactTensorDensity k a A z.1*compactTensorDensity k a A z.2*
    (∏ i:Fin k,compactFrequency (z.1 i)*compactFrequency (z.2 i)/(compactFrequency (z.1 i)+compactFrequency (z.2 i))))=
    fun z=>∑ j∈A,∑ l∈A,G j l z:=funext (compact_zero_gram_expand a A)
  have heB:(fun v:Fin k→ℝ=>(∑ j∈A,∏ i,b i (j i) (v i))^2)=fun v=>∑ j∈A,∑ l∈A,P j l v:=funext (compact_zero_physical_expand b A)
  rw [he,heB]
  change (∫ z,∑ j∈A,∑ l∈A,G j l z)=∫ v,∑ j∈A,∑ l∈A,P j l v ∂μ
  rw [integral_finsetSum A (fun j _=>integrable_finsetSum A (fun l _=>hG j l)),integral_finsetSum A (fun j _=>integrable_finsetSum A (fun l _=>hB j l))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_finsetSum A (fun l _=>hG j l),integral_finsetSum A (fun l _=>hB j l)]
  exact Finset.sum_congr rfl (fun l _=>hPair j l)
#print axioms compact_zero_gram_combine
end
end Erdos287.CompactPole
