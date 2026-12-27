import PrunedDenseAbsorber
open scoped BigOperators
namespace Erdos287
/-- Charging original holes by their total count is often too
pessimistic for a large stride K. Count only hits on the actual
cofactor pool or its immediate neighboring arithmetic progressions. -/
def blockedMultipleHits (J F:Finset ℕ) (K:ℕ) : Finset ℕ :=
    J.filter (fun j=>K*j∈F∨K*j-1∈F∨K*j+1∈F)

theorem protected_pool_exact_complement (J F:Finset ℕ) (K:ℕ):
    J\protectedMultiplePool J F K=blockedMultipleHits J F K:=by
  classical
  ext j
  simp [protectedMultiplePool,blockedMultipleHits]
  tauto

theorem protected_effective_loss (J F:Finset ℕ) (K:ℕ) :
    J.card=(protectedMultiplePool J F K).card+(blockedMultipleHits J F K).card:=by
  have h:=Finset.card_sdiff_of_subset (Finset.filter_subset (fun j=>K*j∉F ∧ K*j-1∉F ∧ K*j+1∉F) J)
  change (J\protectedMultiplePool J F K).card=J.card-(protectedMultiplePool J F K).card at h
  rw [protected_pool_exact_complement] at h
  have hh: (protectedMultiplePool J F K).card≤J.card:=Finset.card_filter_le _ _
  omega

/-- Removing the union of two forbidden sets is no worse than
adding their separate effective deletion budgets. -/
theorem effective_hit_union (J F G:Finset ℕ) (K:ℕ):
    (blockedMultipleHits J (F∪G) K).card≤
      (blockedMultipleHits J F K).card+(blockedMultipleHits J G K).card:=by
  have he:blockedMultipleHits J (F∪G) K=(blockedMultipleHits J F K)∪(blockedMultipleHits J G K):=by
    ext j
    simp [blockedMultipleHits]
    tauto
  rw [he]
  exact Finset.card_union_le _ _

/-- More precise conditional use of the dense unit-fraction
theorem: only effective losses in the reserve are relevant. -/
theorem effective_dense_absorber_transfer (J F:Finset ℕ) (K N:ℕ)
    (hK:0<K) (c ε:ℝ)
    (hJ:J⊆Finset.Icc 1 N)
    (hm:(c+2*ε)*N≤(J.card:ℝ))
    (hF:((blockedMultipleHits J F K).card:ℝ)≤ε*N)
    (hrobust:∀ A⊆Finset.Icc 1 N,(c+ε)*N≤(A.card:ℝ)→∃ B⊆A,gridMass B=1):
    ∃ A⊆protectedMultiplePool J F K,
      gridMass (A.image (fun j=>K*j))=1/K:=by
  have hsub:protectedMultiplePool J F K⊆Finset.Icc 1 N:=(Finset.filter_subset _ _).trans hJ
  have h:=protected_effective_loss J F K
  have hc:(J.card:ℝ)=(protectedMultiplePool J F K).card+(blockedMultipleHits J F K).card:=by exact_mod_cast h
  obtain ⟨A,hA,hAeq⟩:=hrobust _ hsub (by linarith)
  exact ⟨A,hA,multiple_absorber_mass A K hK hAeq⟩

#print axioms protected_effective_loss
#print axioms effective_hit_union
#print axioms effective_dense_absorber_transfer
end Erdos287
