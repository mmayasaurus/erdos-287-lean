module
public import OmissionCanonical
public import Mathlib.Data.Finset.Image
@[expose] public section
namespace Erdos287
open scoped BigOperators

noncomputable def allMasses (U : Finset Nat) : Finset ℚ :=
  U.powerset.image reciprocalMass
noncomputable def independentMasses (U : Finset Nat) : Finset ℚ :=
  by classical exact (U.powerset.filter IndependentSites).image reciprocalMass

/-- Every reciprocal subset sum is a sum of two independent-set sums.
    Thus path independence cannot change the entropy order. -/
theorem independent_entropy_barrier (U : Finset Nat) :
    (allMasses U).card≤(independentMasses U).card^2 := by
  classical
  let F := independentMasses U
  let P := F.product F
  have hsub : allMasses U⊆P.image (fun z=>z.1+z.2) := by
    intro s hs
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨A,B,hA,hB,hd,hU⟩ := parity_independent_partition S
    have ha : A⊆U := by
      rw [←hU] at hS
      exact Finset.subset_union_left.trans (Finset.mem_powerset.mp hS)
    have hb : B⊆U := by
      rw [←hU] at hS
      exact Finset.subset_union_right.trans (Finset.mem_powerset.mp hS)
    refine Finset.mem_image.mpr ⟨(reciprocalMass A,reciprocalMass B),?_,?_⟩
    · apply Finset.mem_product.mpr
      exact ⟨Finset.mem_image.mpr ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ha,hA⟩,rfl⟩,
        Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hb,hB⟩,rfl⟩⟩
    · change reciprocalMass A+reciprocalMass B=reciprocalMass S
      unfold reciprocalMass
      rw [←Finset.sum_union hd,hU]
  calc
    _ ≤ (P.image (fun z=>z.1+z.2)).card := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le
    _ = _ := by simp [P,F,pow_two]

#print axioms independent_entropy_barrier
end Erdos287
