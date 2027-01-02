import CompactPengFortyGroups
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def compactGroupedCount {k G:ℕ} (A:Fin k→ℕ) (group:Fin k→Fin G) (r:ℕ) (g:Fin G):ℝ :=
  ∑ i:Fin k, if group i=g ∧ (A i*r+1).Prime then 1 else 0

def compactCommonWeight {k:ℕ} (A:Fin k→ℕ) (W:ℕ) (lam:(Fin k→ℕ)→₀ℝ) (r:ℕ):ℝ :=
  if W∣r then compactSieveSquare A lam r else 0

theorem compact_group_count_nonneg {k G:ℕ} (A:Fin k→ℕ) (group:Fin k→Fin G) (r:ℕ) (g:Fin G):
    0≤compactGroupedCount A group r g:=by
  unfold compactGroupedCount
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> norm_num

theorem compact_common_weight_nonneg {k:ℕ} (A:Fin k→ℕ) (W:ℕ) (lam:(Fin k→ℕ)→₀ℝ) (r:ℕ):
    0≤compactCommonWeight A W lam r:=by
  unfold compactCommonWeight
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem compact_first_aggregation {k G:ℕ} (A:Fin k→ℕ) (group:Fin k→Fin G) (W L R:ℕ)
    (lam:(Fin k→ℕ)→₀ℝ):
    groupFirstMoment (Ioc L R) (compactCommonWeight A W lam) (compactGroupedCount A group)=
      ∑ i,compactOrdinaryPrimeCount A W L R i lam:=by
  unfold groupFirstMoment compactGroupedCount compactOrdinaryPrimeCount
  simp_rw [mul_sum]
  rw [sum_comm (s:=(Ioc L R)) (t:=(univ:Finset (Fin G)))]
  simp_rw [sum_comm (s:=Ioc L R) (t:=(univ:Finset (Fin k)))]
  rw [sum_comm (s:=(univ:Finset (Fin G))) (t:=(univ:Finset (Fin k)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  by_cases hw:W∣r <;> by_cases hp:(A i*r+1).Prime
  · simp [compactCommonWeight,hw,hp,Finset.sum_ite_eq]
  · simp [compactCommonWeight,hw,hp]
  · simp [compactCommonWeight,hw,hp]
  · simp [compactCommonWeight,hw,hp]

/-- The exact group second moment is the sum of the single counts and
ordered within-group off-diagonal prime pairs. -/
theorem compact_second_aggregation {k G:ℕ} (A:Fin k→ℕ) (group:Fin k→Fin G) (W L R:ℕ)
    (lam:(Fin k→ℕ)→₀ℝ):
    groupSecondMoment (Ioc L R) (compactCommonWeight A W lam) (compactGroupedCount A group)=
      ∑ i,∑ j,if group i=group j then compactOrdinaryPairCount A W L R i j lam else 0:=by
  classical
  unfold groupSecondMoment compactGroupedCount compactOrdinaryPairCount
  simp_rw [pow_two,Finset.sum_mul_sum,Finset.mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ) (t:=Ioc L R)]
  -- Reorder the finite group sum so the unique group can be evaluated.
  simp_rw [sum_comm (s:=(univ:Finset (Fin G))) (t:=(univ:Finset (Fin k)))]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  split_ifs with hg
  · apply sum_congr rfl
    intro r _
    by_cases hw:W∣r <;> by_cases hp:(A i*r+1).Prime <;> by_cases hq:(A j*r+1).Prime <;>
      simp [compactCommonWeight,hw,hp,hq,hg,Finset.sum_ite_eq]
  · apply Finset.sum_eq_zero
    intro r _
    apply Finset.sum_eq_zero
    intro g _
    by_cases hi:group i=g
    · have hj:group j≠g:=by intro hj;exact hg (hi.trans hj.symm)
      simp [hi,hj]
    · simp [hi]
#print axioms compact_first_aggregation
#print axioms compact_second_aggregation
end
end Erdos287.CompactPole
