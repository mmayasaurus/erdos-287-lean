import CompactPengOrdinaryWeightMoment
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1000000
def compactReindex {k:ℕ} (e:Equiv.Perm (Fin k)) (α:Type*):(Fin k→α)≃(Fin k→α) where
  toFun d:=d∘e
  invFun d:=d∘e.symm
  left_inv d:=by funext i;simp
  right_inv d:=by funext i;simp
@[simp] theorem compactReindex_apply {k:ℕ} (e:Equiv.Perm (Fin k)) {α:Type*} (d:Fin k→α) (i:Fin k):
    compactReindex e α d i=d (e i):=rfl
@[simp] theorem compactReindex_symm_apply {k:ℕ} (e:Equiv.Perm (Fin k)) {α:Type*} (d:Fin k→α) (i:Fin k):
    (compactReindex e α).symm d i=d (e.symm i):=rfl
theorem compact_admissible_reindex (n:ℕ) (e:Equiv.Perm (Fin (n+2))) (h δ:ℝ)
    (d:Fin (n+2)→Fin (n+2)):
    compactReindex e (Fin (n+2)) d∈compactJointAdmissible n h δ ↔ d∈compactJointAdmissible n h δ:=by
  simp only [compactJointAdmissible,Finset.mem_filter,Finset.mem_univ,true_and,compactReindex_apply]
  rw [Equiv.sum_comp e (fun i=>((d i:ℕ):ℝ)+1)]
theorem compact_coefficient_reindex (n:ℕ) (e:Equiv.Perm (Fin (n+2))) (u:ℝ→ℝ) (h δ N:ℝ) (d:Fin (n+2)→ℕ):
    compactJointRealCoefficient n u h δ N (compactReindex e ℕ d)=compactJointRealCoefficient n u h δ N d:=by
  classical
  unfold compactJointRealCoefficient
  apply Finset.sum_bij (fun j _=>(compactReindex e (Fin (n+2))).symm j)
  · intro j hj
    have H:= (compact_admissible_reindex n e h δ ((compactReindex e (Fin (n+2))).symm j)).mp
    exact H (by simpa only [Equiv.apply_symm_apply] using hj)
  · intro j _ j' _ he
    exact (compactReindex e (Fin (n+2))).symm.injective he
  · intro j hj
    refine ⟨compactReindex e (Fin (n+2)) j,(compact_admissible_reindex n e h δ j).mpr hj,by simp⟩
  · intro j hj
    simp only [compactReindex_apply,compactReindex_symm_apply]
    let F:Fin (n+2)→ℝ:=fun i=>(ArithmeticFunction.moebius (d i):ℝ)*kernelExtPrimitive (compactPhysicalCell u h (j (e.symm i))) u h 1 (Real.log (d i)/Real.log N)
    calc
      _=∏ i,F (e i):=by
        apply Finset.prod_congr rfl
        intro i hi
        simp [F]
      _=∏ i,F i:=Equiv.prod_comp e F
      _=_:=rfl
#print axioms compact_coefficient_reindex
end
end Erdos287.CompactPole
