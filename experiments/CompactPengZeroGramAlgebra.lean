import CompactPengZeroCross
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000

def compactZeroPhysicalCross {k:ℕ} (a b:Fin k→ℝ→ℂ) (v:Fin k→ℝ):ℂ:=
  ∏ i,a i (v i)*b i (v i)

theorem compact_zero_gram_expand {k:ℕ} (a:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k))
    (z:((Fin k→ℝ)×(Fin k→ℝ))):
    compactTensorDensity k a A z.1*compactTensorDensity k a A z.2*
      (∏ i:Fin k,compactFrequency (z.1 i)*compactFrequency (z.2 i)/(compactFrequency (z.1 i)+compactFrequency (z.2 i)))=
      ∑ j∈A,∑ l∈A,compactZeroCross (fun i=>a i (j i)) (fun i=>a i (l i)) z:=by
  unfold compactTensorDensity compactZeroCross
  rw [Finset.sum_mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]

theorem compact_zero_physical_expand {k:ℕ} (b:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (v:Fin k→ℝ):
    (∑ j∈A,∏ i,b i (j i) (v i))^2=
      ∑ j∈A,∑ l∈A,compactZeroPhysicalCross (fun i=>b i (j i)) (fun i=>b i (l i)) v:=by
  rw [pow_two,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro l hl
  exact Finset.prod_mul_distrib.symm
#print axioms compact_zero_gram_expand
#print axioms compact_zero_physical_expand
end
end Erdos287.CompactPole
