import GrowingPoleBudget
open scoped BigOperators
namespace Erdos287

/-- A fixed set F of forbidden original sites blocks at most
three cofactor positions per forbidden site, irrespective of K. -/
def protectedMultiplePool (J F:Finset ℕ) (K:ℕ):Finset ℕ:=
    J.filter (fun j=>K*j∉F ∧ K*j-1∉F ∧ K*j+1∉F)

theorem protected_multiple_loss (J F:Finset ℕ) (K:ℕ) (hK:0<K):
    (J\protectedMultiplePool J F K).card≤3*F.card:=by
  classical
  let B:=F∪(F.image (fun z=>z+1))∪(F.image (fun z=>z-1))
  let L:=J\protectedMultiplePool J F K
  have hpos:∀ j∈L,K*j∈B:=by
    intro j hj
    have hj' := Finset.mem_sdiff.mp hj
    by_cases h1:K*j∈F
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    by_cases h2:K*j-1∈F
    · by_cases hj0:j=0
      · subst j
        simp at h1 h2
        contradiction
      · have h:0<K*j:=Nat.mul_pos hK (Nat.pos_of_ne_zero hj0)
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨K*j-1,h2,by omega⟩))
    by_cases h3:K*j+1∈F
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨K*j+1,h3,by omega⟩)
    exact False.elim (hj'.2 (Finset.mem_filter.mpr ⟨hj'.1,h1,h2,h3⟩))
  have hsub:L.image (fun j=>K*j)⊆B:=by
    intro n hn
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hn
    exact hpos j hj
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun i j h=>Nat.eq_of_mul_eq_mul_left hK h)] at hc
  have h1:=Finset.card_union_le (F∪F.image (fun z=>z+1)) (F.image (fun z=>z-1))
  have h2:=Finset.card_union_le F (F.image (fun z=>z+1))
  have h3:(F.image (fun z=>z+1)).card≤F.card:=Finset.card_image_le
  have h4:(F.image (fun z=>z-1)).card≤F.card:=Finset.card_image_le
  change L.card≤3*F.card
  dsimp [B] at hc
  omega

theorem protected_multiple_pool_size (J F:Finset ℕ) (K:ℕ) (hK:0<K):
    J.card≤(protectedMultiplePool J F K).card+3*F.card:=by
  have h:=protected_multiple_loss J F K hK
  have hsub:protectedMultiplePool J F K⊆J:=Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset hsub] at h
  have hle:(protectedMultiplePool J F K).card≤J.card:=Finset.card_le_card hsub
  omega

/-- Density margin transfers to the pruned cofactor reserve.
This is the finite input to a robust unit-fraction subset theorem,
not an assumption that that analytic theorem is already in Lean. -/
theorem protected_density_transfer (J F:Finset ℕ) (K N:ℕ) (hK:0<K)
    (c ε:ℝ) (hJ:(c+2*ε)*N≤(J.card:ℝ))
    (hF:3*(F.card:ℝ)≤ε*N):
    (c+ε)*N≤((protectedMultiplePool J F K).card:ℝ):=by
  have h:=protected_multiple_pool_size J F K hK
  have hq:(J.card:ℝ)≤(protectedMultiplePool J F K).card+3*(F.card:ℝ):=by exact_mod_cast h
  linarith
#print axioms protected_multiple_loss
#print axioms protected_density_transfer
end Erdos287
