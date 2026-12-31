import CompactDemandRestrictedRank
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def demandToggle {α:Type*} [DecidableEq α] (T U:Finset α):Finset α := (T\U)∪(U\T)

def demandCubeResidues {α:Type*} [DecidableEq α] (D F:Finset α) (w:α→ℕ) (m:ℕ)
    (T:α→Finset α):Finset ℕ:=
  (D ×ˢ F.powerset).image (fun q=>((∑ x∈D,w x)+(∑ x∈demandToggle (T q.1) q.2,w x))%m)

theorem demand_toggle_subset {α:Type*} [DecidableEq α] (T U C:Finset α)
    (hT:T⊆C) (hU:U⊆C):demandToggle T U⊆C := by
  unfold demandToggle
  exact Finset.union_subset (Finset.sdiff_subset.trans hT) (Finset.sdiff_subset.trans hU)

theorem demand_cube_subset {α:Type*} [DecidableEq α] (R D F:Finset α)
    (w:α→ℕ) (m:ℕ) (T:α→Finset α)
    (hT:∀ d∈D,T d⊆R\D) (hF:F⊆R\D):
    demandCubeResidues D F w m T⊆shiftedDemandResidues R D w m := by
  intro r hr
  obtain ⟨⟨d,U⟩,hq,rfl⟩:=Finset.mem_image.mp hr
  obtain ⟨hd,hU⟩:=Finset.mem_product.mp hq
  exact Finset.mem_image.mpr ⟨demandToggle (T d) U,
    Finset.mem_powerset.mpr (demand_toggle_subset _ _ _ (hT d hd) ((Finset.mem_powerset.mp hU).trans hF)),rfl⟩

theorem demand_cube_reflect_rank {α:Type*} [DecidableEq α] (R D F:Finset α)
    (w:α→ℕ) (m:ℕ) (T:α→Finset α) (hm:0 < m)
    (hD:D⊆R) (hT:∀ d∈D,T d⊆R\D) (hF:F⊆R\D):
    ((demandCubeResidues D F w m T)∪
      ((demandCubeResidues D F w m T).image (demandReflect m (demandCentre R D w)))).card
      ≤ (shiftedDemandResidues R D w m).card := by
  apply Finset.card_le_card
  intro r hr
  rcases Finset.mem_union.mp hr with hh|hh
  · exact demand_cube_subset R D F w m T hT hF hh
  · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hh
    exact shifted_reflect_mem R D w m hm hD q (demand_cube_subset R D F w m T hT hF hq)

theorem exists_demand_cube_witnesses {α:Type*} [DecidableEq α] (R D:Finset α)
    (w:α→ℕ) (m:ℕ) (hD:D⊆R)
    (hbad:¬∃ S⊆R,D⊆S ∧ m∣∑ x∈S,w x)
    (hmin:∀ d∈D,∃ S⊆R,D.erase d⊆S ∧ m∣∑ x∈S,w x):
    ∃ T:α→Finset α, (∀ d∈D,T d⊆R\D) ∧
      (∀ d∈D,((∑ x∈D,w x)+(∑ x∈T d,w x))%m=w d%m) := by
  classical
  have h:∀ d:α,∃ T:Finset α,T⊆R\D ∧
      (d∈D→((∑ x∈D,w x)+(∑ x∈T,w x))%m=w d%m) := by
    intro d
    by_cases hd:d∈D
    · have he:=demand_single_residue_mem R D w m hD hbad hmin d hd
      obtain ⟨T,hT,hEq⟩:=Finset.mem_image.mp he
      exact ⟨T,Finset.mem_powerset.mp hT,fun _=>hEq⟩
    · exact ⟨∅,Finset.empty_subset _,fun hh=>False.elim (hd hh)⟩
  choose T hT hsum using h
  exact ⟨T,fun d _=>hT d,fun d hd=>hsum d hd⟩

theorem demand_cube_contains_rank {α:Type*} [DecidableEq α] (D F:Finset α)
    (w:α→ℕ) (m:ℕ) (T:α→Finset α)
    (hw:∀ d∈D,((∑ x∈D,w x)+(∑ x∈T d,w x))%m=w d%m):
    D.image (fun d=>w d%m)⊆demandCubeResidues D F w m T := by
  intro r hr
  obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hr
  refine Finset.mem_image.mpr ⟨(d,∅),Finset.mem_product.mpr ⟨hd,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩,?_⟩
  simpa [demandToggle] using hw d hd

#print axioms demand_cube_subset
#print axioms demand_cube_reflect_rank
#print axioms exists_demand_cube_witnesses
#print axioms demand_cube_contains_rank
end Erdos287
