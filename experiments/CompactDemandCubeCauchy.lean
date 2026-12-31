import CompactDemandCubeAdditive
open scoped BigOperators Pointwise
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem demand_cube_cauchy_rank {α:Type*} [DecidableEq α] (p:ℕ) [Fact p.Prime]
    (R D F:Finset α) (w:α→ℕ) (T:α→Finset α)
    (hD:D⊆R) (hne:D.Nonempty) (hT:∀ d∈D,T d⊆R\D) (hF:F⊆R\D):
    min p (((witnessAnchors p D F w T)∪
      (witnessAnchors p D F w T).image (fun a=>(demandCentre R D w:ZMod p)-
        ((∑ x∈F,w x:ℕ):ZMod p)-a)).card+(subsetWeights p F w).card-1)
      ≤ (shiftedDemandResidues R D w p).card := by
  classical
  let A:=witnessAnchors p D F w T∪
    (witnessAnchors p D F w T).image (fun a=>(demandCentre R D w:ZMod p)-
      ((∑ x∈F,w x:ℕ):ZMod p)-a)
  let H:=subsetWeights p F w
  have hA:A.Nonempty:=by
    obtain ⟨d,hd⟩:=hne
    exact ⟨_,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d,hd,rfl⟩)⟩
  have hH:H.Nonempty:=⟨0,Finset.mem_image.mpr ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _),by simp⟩⟩
  have hcd:=ZMod.cauchy_davenport (Fact.out : p.Prime) hA hH
  have hu:=Finset.card_le_card (demand_anchor_reflection_subset p R D F w T hD hT hF)
  exact hcd.trans (hu.trans Finset.card_image_le)

theorem demand_cube_cauchy_strict {α:Type*} [DecidableEq α] (p:ℕ) [Fact p.Prime]
    (R D F:Finset α) (w:α→ℕ) (T:α→Finset α)
    (hD:D⊆R) (hne:D.Nonempty) (hT:∀ d∈D,T d⊆R\D) (hF:F⊆R\D)
    (hbad:¬∃ S⊆R,D⊆S ∧ p∣∑ x∈S,w x):
    ((witnessAnchors p D F w T)∪
      (witnessAnchors p D F w T).image (fun a=>(demandCentre R D w:ZMod p)-
        ((∑ x∈F,w x:ℕ):ZMod p)-a)).card+(subsetWeights p F w).card≤p := by
  have h:=demand_cube_cauchy_rank p R D F w T hD hne hT hF
  have hz:=demand_residue_card_limit R D w p (Fact.out : p.Prime).pos hD hbad
  have hp0:0 < p:=(Fact.out : p.Prime).pos
  omega

#print axioms demand_cube_cauchy_rank
#print axioms demand_cube_cauchy_strict
end Erdos287
