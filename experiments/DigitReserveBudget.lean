import RowCauchySaturation
import ReserveGridExtension
open scoped Pointwise BigOperators
namespace Erdos287

def digitMenu (p:ℕ) (w:ℕ→ℕ) (C:Finset ℕ) : Finset (ZMod p) :=
  insert 0 (C.image (fun i=>(w i:ZMod p)))

/-- Each disjoint block supplies at most one deletion; realize every
residue in the sum of the menus with a bounded number of deletions. -/
theorem digit_block_witness (p:ℕ) (w:ℕ→ℕ) (L:List (Finset ℕ))
    (hd:L.Pairwise Disjoint) (r:ZMod p)
    (hr:r∈blockResidues p (L.map (digitMenu p w))) :
    ∃ S⊆L.toFinset.biUnion id,S.card≤L.length ∧ (∑ i∈S,(w i:ZMod p))=r := by
  classical
  induction L generalizing r with
  | nil=>
    have he:r=0:=by simpa [blockResidues] using hr
    exact ⟨∅,Finset.empty_subset _,by simp,by simp [he]⟩
  | cons C L ih=>
    have hp := List.pairwise_cons.mp hd
    simp only [List.map_cons,blockResidues] at hr
    obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp hr
    obtain ⟨S,hS,hcard,hs⟩:=ih hp.2 y hy
    have hsub:S⊆(C::L).toFinset.biUnion id := by
      intro i hi
      obtain ⟨D,hD,hiD⟩:=Finset.mem_biUnion.mp (hS hi)
      exact Finset.mem_biUnion.mpr ⟨D,by simp [List.mem_toFinset.mp hD],hiD⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨S,hsub,by simp;omega,by simpa using hs⟩
    · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
      have hnot:i∉S := by
        intro hiS
        obtain ⟨D,hD,hiD⟩:=Finset.mem_biUnion.mp (hS hiS)
        exact Finset.disjoint_left.mp (hp.1 D (List.mem_toFinset.mp hD)) hi hiD
      refine ⟨insert i S,Finset.insert_subset_iff.mpr ⟨?_,hsub⟩,?_,?_⟩
      · exact Finset.mem_biUnion.mpr ⟨C,by simp,hi⟩
      · rw [Finset.card_insert_of_notMem hnot]; simp; omega
      · rw [Finset.sum_insert hnot,hs]

/-- Enough distinct nonzero digit weights across disjoint blocks
gives all residues with at most one deletion per block. -/
theorem digit_reserve_bounded_cover (p:ℕ) (hp:p.Prime) (w:ℕ→ℕ) (L:List (Finset ℕ))
    (hd:L.Pairwise Disjoint)
    (hinj:∀ C∈L,Set.InjOn (fun i:ℕ=>(w i:ZMod p)) C)
    (hnz:∀ C∈L,∀ i∈C,(w i:ZMod p)≠0)
    (hsize:p≤(L.map Finset.card).sum+1) :
    ∀ r:ZMod p,∃ S⊆L.toFinset.biUnion id,S.card≤L.length ∧ (∑ i∈S,(w i:ZMod p))=r := by
  intro r
  apply digit_block_witness p w L hd r
  apply blockResidues_full p hp
  · intro B hB
    obtain ⟨C,hC,rfl⟩:=List.mem_map.mp hB
    exact ⟨0,by simp [digitMenu]⟩
  · have hcard : ∀ C∈L,(digitMenu p w C).card=C.card+1 := by
      intro C hC
      unfold digitMenu
      rw [Finset.card_insert_of_notMem,Finset.card_image_of_injOn (hinj C hC)]
      intro h
      obtain ⟨i,hi,he⟩:=Finset.mem_image.mp h
      exact hnz C hC i hi he
    have he : blockSurplus p (L.map (digitMenu p w))=(L.map Finset.card).sum := by
      unfold blockSurplus
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro C hC
      simp [hcard C hC]
    rwa [he]

/-- The same residue cover uses only the bounded number of terms
rather than the entire available reserve. -/
theorem digit_reserve_mass_cost (p:ℕ) (hp:p.Prime) (w:ℕ→ℕ) (L:List (Finset ℕ))
    (H:ℕ) (hd:L.Pairwise Disjoint)
    (hinj:∀ C∈L,Set.InjOn (fun i:ℕ=>(w i:ZMod p)) C)
    (hnz:∀ C∈L,∀ i∈C,(w i:ZMod p)≠0)
    (hsize:p≤(L.map Finset.card).sum+1)
    (hH:∀ C∈L,∀ i∈C,w i≤H) :
    ∀ r<p,∃ S⊆L.toFinset.biUnion id,(∑ i∈S,w i)%p=r ∧ ∑ i∈S,w i≤L.length*H := by
  intro r hr
  obtain ⟨S,hS,hcard,hs⟩:=digit_reserve_bounded_cover p hp w L hd hinj hnz hsize (r:ZMod p)
  refine ⟨S,hS,?_,?_⟩
  · rw [←Nat.cast_sum] at hs
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hs
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hr] using hmod
  · calc
      _ ≤ ∑ i∈S,H := Finset.sum_le_sum (by
        intro i hi
        obtain ⟨C,hC,hiC⟩:=Finset.mem_biUnion.mp (hS hi)
        exact hH C (List.mem_toFinset.mp hC) i hiC)
      _ = S.card*H := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
#print axioms digit_block_witness
#print axioms digit_reserve_bounded_cover
#print axioms digit_reserve_mass_cost
end Erdos287
