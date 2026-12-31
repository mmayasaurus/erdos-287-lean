import CompactDemandToggleFixture
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem demand_cube_mono {α:Type*} [DecidableEq α] (D F G:Finset α)
    (w:α→ℕ) (m:ℕ) (T:α→Finset α) (h:F⊆G):
    demandCubeResidues D F w m T⊆demandCubeResidues D G w m T := by
  apply Finset.image_subset_image
  intro q hq
  obtain ⟨hd,hu⟩:=Finset.mem_product.mp hq
  exact Finset.mem_product.mpr ⟨hd,Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hu).trans h)⟩

theorem demand_cube_exact_at_full {α:Type*} [DecidableEq α] (R D:Finset α)
    (w:α→ℕ) (m:ℕ) (T:α→Finset α) (hD:D.Nonempty)
    (hT:∀ d∈D,T d⊆R\D):
    demandCubeResidues D (R\D) w m T=shiftedDemandResidues R D w m := by
  classical
  apply Finset.Subset.antisymm (demand_cube_subset R D (R\D) w m T hT (Finset.Subset.rfl))
  intro r hr
  obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hr
  obtain ⟨d,hd⟩:=hD
  let V:=demandToggle (T d) U
  have hV:V⊆R\D:=demand_toggle_subset _ _ _ (hT d hd) (Finset.mem_powerset.mp hU)
  have he:demandToggle (T d) V=U:=by
    ext x
    simp only [V,demandToggle,Finset.mem_union,Finset.mem_sdiff]
    tauto
  refine Finset.mem_image.mpr ⟨(d,V),Finset.mem_product.mpr ⟨hd,Finset.mem_powerset.mpr hV⟩,?_⟩
  change ((∑ x∈D,w x)+(∑ x∈demandToggle (T d) V,w x))%m=_
  rw [he]

#print axioms demand_cube_mono
#print axioms demand_cube_exact_at_full
end Erdos287
