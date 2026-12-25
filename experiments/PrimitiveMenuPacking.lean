import PrimitiveSignedRow
open scoped BigOperators
/-! A chain of nested prefix sets, with each local menu a subset of the
current block excluding the full block, gives disjoint translated menus
for a primitive zero-sum row. The proof uses actual positional sets. -/
section
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]
def translatedMenu [DecidableEq G] (w : I→G) (P B : Finset I) : Finset G :=
    ((B.powerset.filter fun S=>S≠B).image fun S=>(∑ i∈P,w i)+∑ i∈S,w i)
theorem translated_menu_disjoint [DecidableEq G] (w : I→G)
    (P A Q B : Finset I)
    (hPA : Disjoint P A) (hQB : Disjoint Q B) (hchain : P∪A⊆Q)
    (hzero : ∀ S : Finset I,S.Nonempty → S≠Finset.univ → (∑ i∈S,w i)≠0) :
    Disjoint (translatedMenu w P A) (translatedMenu w Q B) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  obtain ⟨S,hs,hsum⟩ := Finset.mem_image.mp hy1
  obtain ⟨T,ht,htsum⟩ := Finset.mem_image.mp hy2
  obtain ⟨hs',hproperS⟩ := Finset.mem_filter.mp hs
  obtain ⟨ht',hproperT⟩ := Finset.mem_filter.mp ht
  have hS : S⊆A := Finset.mem_powerset.mp hs'
  have hT : T⊆B := Finset.mem_powerset.mp ht'
  have hd1 : Disjoint P S := hPA.mono_right hS
  have hd2 : Disjoint Q T := hQB.mono_right hT
  have hsub : P∪S⊆Q∪T := by
    apply Finset.Subset.trans _ Finset.subset_union_left
    exact (Finset.union_subset_union_right hS).trans hchain
  let U := (Q∪T)\(P∪S)
  have hUn : U.Nonempty := by
    obtain ⟨a,ha,han⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS,hproperS⟩))
    refine ⟨a,Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hchain (Finset.mem_union_right _ ha)),?_⟩⟩
    intro hh
    rcases Finset.mem_union.mp hh with hh|hh
    · exact Finset.disjoint_left.mp hPA hh ha
    · exact han hh
  have hUp : U≠Finset.univ := by
    obtain ⟨b,hb,hbn⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT,hproperT⟩))
    intro he
    have hu : b∈U := he ▸ Finset.mem_univ b
    have hh := (Finset.mem_sdiff.mp hu).1
    rcases Finset.mem_union.mp hh with hh|hh
    · exact Finset.disjoint_left.mp hQB hh hb
    · exact hbn hh
  have hsumU : (∑ i∈U,w i)+(∑ i∈P∪S,w i)=∑ i∈Q∪T,w i :=
    Finset.sum_sdiff hsub
  rw [Finset.sum_union hd1,Finset.sum_union hd2,hsum,htsum] at hsumU
  exact hzero U hUn hUp (by exact add_right_cancel (show (∑ i∈U,w i)+y=0+y by simpa using hsumU))
#print axioms translated_menu_disjoint
end
/-- Finite partition menu packing by cardinality. -/
theorem menu_pack_bound {R G : Type*} [DecidableEq R] [DecidableEq G] [Fintype G]
    (rows : Finset R) (M : R→Finset G)
    (h : ∀ r∈rows,∀ s∈rows,r≠s → Disjoint (M r) (M s)) :
    (∑ r∈rows,(M r).card)≤Fintype.card G := by
  have hd : (↑rows : Set R).PairwiseDisjoint M := by
    intro r hr s hs hne
    exact h r hr s hs hne
  rw [←Finset.card_biUnion hd]
  exact Finset.card_le_univ _
#print axioms menu_pack_bound
