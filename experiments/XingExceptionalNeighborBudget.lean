import XingFilledResidualJoin
import XingShortForbiddenSet
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- Only holes outside the already sieved forced-omission set cost
arbitrary-deletion budget. Their two neighbors suffice; the reserve
site itself can always be filled without changing the high quotient. -/
def xingNeighborCharge (H:Finset ℕ):Finset ℕ :=
  H.biUnion fun n=>({n-1,n+1}:Finset ℕ)

theorem xing_neighbor_charge_card (H:Finset ℕ):
    (xingNeighborCharge H).card≤2*H.card:=by
  unfold xingNeighborCharge
  calc
    _≤∑ n∈H,({n-1,n+1}:Finset ℕ).card:=Finset.card_biUnion_le
    _≤∑ _n∈H,2:=Finset.sum_le_sum (fun n _=>(Finset.card_insert_le _ _).trans (by simp))
    _=2*H.card:=by simp [mul_comm]

theorem xing_exceptional_neighbors_selected (A F H:Finset ℕ) (a M n:ℕ)
    (han:a<n) (hnM:n<M)
    (hH:Finset.Icc a M\A⊆F∪H)
    (hl:n-1∉F) (hr:n+1∉F) (hcharge:n∉xingNeighborCharge H):
    n-1∈A∧n+1∈A:=by
  constructor
  · by_contra! h
    have hh:=hH (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h⟩)
    have hH':n-1∈H:=(Finset.mem_union.mp hh).resolve_left hl
    apply hcharge
    exact Finset.mem_biUnion.mpr ⟨n-1,hH',by simp;omega⟩
  · by_contra! h
    have hh:=hH (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h⟩)
    have hH':n+1∈H:=(Finset.mem_union.mp hh).resolve_left hr
    apply hcharge
    exact Finset.mem_biUnion.mpr ⟨n+1,hH',by simp⟩

#print axioms xing_neighbor_charge_card
#print axioms xing_exceptional_neighbors_selected
end
end Erdos287
