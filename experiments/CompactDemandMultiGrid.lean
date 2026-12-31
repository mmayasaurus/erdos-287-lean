import CompactDemandGridFixture331
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def multiGridResidues {α:Type*} [DecidableEq α] (D F:Finset α)
    (A:Finset (Finset α)) (w:α→ℕ) (m:ℕ):Finset ℕ :=
  (A ×ˢ F.powerset).image (fun q=>((∑ x∈D,w x)+(∑ x∈q.1∪q.2,w x))%m)

theorem multi_grid_subset {α:Type*} [DecidableEq α] (R D F:Finset α)
    (A:Finset (Finset α)) (w:α→ℕ) (m:ℕ)
    (hA:∀ U∈A,U⊆R\D) (hF:F⊆R\D):
    multiGridResidues D F A w m⊆shiftedDemandResidues R D w m := by
  intro r hr
  obtain ⟨⟨U,V⟩,hUV,rfl⟩:=Finset.mem_image.mp hr
  obtain ⟨hU,hV⟩:=Finset.mem_product.mp hUV
  exact Finset.mem_image.mpr ⟨U∪V,Finset.mem_powerset.mpr
    (Finset.union_subset (hA U hU) ((Finset.mem_powerset.mp hV).trans hF)),rfl⟩

theorem multi_grid_reflected_subset {α:Type*} [DecidableEq α] (R D F:Finset α)
    (A:Finset (Finset α)) (w:α→ℕ) (m:ℕ)
    (hm:0 < m) (hD:D⊆R) (hA:∀ U∈A,U⊆R\D) (hF:F⊆R\D):
    (multiGridResidues D F A w m ∪
      (multiGridResidues D F A w m).image (demandReflect m (demandCentre R D w)))⊆
      shiftedDemandResidues R D w m := by
  intro r hr
  rcases Finset.mem_union.mp hr with hr|hr
  · exact multi_grid_subset R D F A w m hA hF hr
  · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hr
    exact shifted_reflect_mem R D w m hm hD q (multi_grid_subset R D F A w m hA hF hq)

def grid331F42:Finset ℕ:={2,3,6,7,14}
def grid331Anchors42:Finset (Finset ℕ):=
  {{4,5},{16,17},∅,{17},{16},{4,12,17},{12},{4,5,16},{12,16},{5,12,16}}

def grid331Multi42:Finset ℕ:=multiGridResidues grid331D grid331F42 grid331Anchors42 grid331W 331
def grid331MultiReflected42:Finset ℕ:=grid331Multi42∪grid331Multi42.image
  (demandReflect 331 (demandCentre grid331R grid331D grid331W))

theorem grid331_multi_card: grid331MultiReflected42.card=252 := by decide +kernel

theorem grid331_multi_exact: grid331MultiReflected42=shiftedDemandResidues grid331R grid331D grid331W 331 := by
  decide +kernel

theorem grid331_multi_certificate: 252≤(shiftedDemandResidues grid331R grid331D grid331W 331).card := by
  have hs:=multi_grid_reflected_subset grid331R grid331D grid331F42 grid331Anchors42 grid331W 331
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hc:=Finset.card_le_card hs
  change grid331MultiReflected42.card≤_ at hc
  rw [grid331_multi_card] at hc
  exact hc

#print axioms multi_grid_subset
#print axioms multi_grid_reflected_subset
#print axioms grid331_multi_card
#print axioms grid331_multi_exact
#print axioms grid331_multi_certificate
end Erdos287
