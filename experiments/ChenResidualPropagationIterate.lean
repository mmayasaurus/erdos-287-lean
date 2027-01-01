import ChenResidualPropagation
import XingPinnedPropagation
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Interleave exact residual grid propagation with forced
neighbors, so each arithmetic deletion may produce more pins. -/
def residualGapStep (a M:ℕ) (z:ℚ) (P:Finset ℕ×Finset ℕ):Finset ℕ×Finset ℕ :=
  let Q:=residualGridPropagate P.1 P.2 z
  (Q.1,Q.2∪xingForcedNeighbors Q.1 a M)

theorem residual_gap_step_sound (a M:ℕ) (z:ℚ) (P:Finset ℕ×Finset ℕ) (S:Finset ℕ)
    (hV:∀ n∈P.1,0<n) (hU:S⊆P.1) (hP:P.2⊆S)
    (hg:gapSafe S a M) (hs:∑ n∈S,(1:ℚ)/n=z):
    S⊆(residualGapStep a M z P).1∧(residualGapStep a M z P).2⊆S := by
  let Q:=residualGridPropagate P.1 P.2 z
  have h:=residual_grid_propagate_sound P.1 P.2 S z hV hU hP hs
  change S⊆Q.1∧Q.2⊆S at h
  exact ⟨h.1,Finset.union_subset h.2 (xing_forced_neighbors_selected S Q.1 a M h.1 hg)⟩

theorem residual_gap_step_shrinks (a M:ℕ) (z:ℚ) (P:Finset ℕ×Finset ℕ):
    (residualGapStep a M z P).1⊆P.1 := by
  intro n hn
  exact (Finset.mem_filter.mp hn).1

theorem residual_gap_iterate_sound (a M t:ℕ) (z:ℚ) (P:Finset ℕ×Finset ℕ) (S:Finset ℕ)
    (hV:∀ n∈P.1,0<n) (hU:S⊆P.1) (hP:P.2⊆S)
    (hg:gapSafe S a M) (hs:∑ n∈S,(1:ℚ)/n=z):
    let Q:=(residualGapStep a M z)^[t] P
    (∀ n∈Q.1,0<n) ∧ S⊆Q.1∧Q.2⊆S := by
  induction t with
  | zero=>exact ⟨hV,hU,hP⟩
  | succ t ih=>
    dsimp only
    rw [Function.iterate_succ_apply']
    exact ⟨fun n hn=>ih.1 n (residual_gap_step_shrinks a M z _ hn),
      residual_gap_step_sound a M z _ S ih.1 ih.2.1 ih.2.2 hg hs⟩

#print axioms residual_gap_step_sound
#print axioms residual_gap_iterate_sound
end
end Erdos287
