import CompactPengRootWeightTotal
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000

/-- Sum the relative root-density error without losing a power of N. -/
theorem compact_root_collision_sum (P:Finset ℕ) (N I:ℝ) (c R:ℕ→ℝ)
    (hN:2≤N) (hl:80≤log N) (hI:0≤I)
    (hP:∀ p∈P,p.Prime) (hPN:∀ p∈P,(p:ℝ)≤N)
    (hc:∀ T∈P.powerset,|c (∏ p∈T,p)|≤(6:ℝ)^T.card)
    (he:∀ T∈P.powerset,|R (∏ p∈T,p)|≤ I/((∏ p∈T,p).totient:ℝ)):
    |∑ T∈P.powerset,c (∏ p∈T,p)*R (∏ p∈T,p)|≤I*(6*log N)^6:=by
  apply (abs_sum_le_sum_abs _ _).trans
  simp_rw [abs_mul]
  calc
    _≤∑ T∈P.powerset, |c (∏ p∈T,p)| * (I/((∏ p∈T,p).totient:ℝ)) :=
      sum_le_sum (fun T hT=>mul_le_mul_of_nonneg_left (he T hT) (abs_nonneg _))
    _=I*∑ T∈P.powerset,|c (∏ p∈T,p)|/((∏ p∈T,p).totient:ℝ):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro T hT
      ring
    _≤_:=mul_le_mul_of_nonneg_left (compact_root_weight_total P N hP hPN hN hl c hc) hI
#print axioms compact_root_collision_sum
end
end Erdos287.CompactPole
