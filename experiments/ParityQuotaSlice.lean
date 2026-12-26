import CardinalitySliceRow
open scoped BigOperators
namespace Erdos287

/-- Partition optional sites into two arbitrary disjoint classes
(e.g. odd and even). Separately slice by their cardinalities. -/
theorem two_class_slice_row_allowed (p D:ℕ) (F U V S:Finset ℕ)
    (L H L' H':ℕ→ℕ) (hp:0<p) (hF:F⊆S) (hS:S⊆F∪(U∪V))
    (hd:Disjoint U V)
    (hlo:∀ T⊆U,L T.card≤∑ c∈T,D/c)
    (hhi:∀ T⊆U,(∑ c∈T,D/c)≤H T.card)
    (hlo':∀ T⊆V,L' T.card≤∑ c∈T,D/c)
    (hhi':∀ T⊆V,(∑ c∈T,D/c)≤H' T.card)
    (kGoal:ℕ→ℕ→Prop)
    (hcounts:kGoal ((S\F)∩U).card ((S\F)∩V).card)
    (hbad:∀ k≤U.card,∀ j≤V.card,kGoal k j→
      ((∑ c∈F,D/c)+L k+L' j+p-1)/p>((∑ c∈F,D/c)+H k+H' j)/p)
    (hpass:p∣∑ c∈S,D/c) : False := by
  classical
  let T:=S\F
  let A:=T∩U
  let B:=T∩V
  have hpart:F∪T=S:=by
    ext c
    simp only [T,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · tauto
    · intro h
      by_cases hf:c∈F
      · exact Or.inl hf
      · exact Or.inr ⟨h,hf⟩
  have hdis:Disjoint F T:=Finset.disjoint_left.mpr (fun c hc h=>(Finset.mem_sdiff.mp h).2 hc)
  have hTU:T⊆U∪V:=fun c hc=>(Finset.mem_union.mp (hS (Finset.mem_sdiff.mp hc).1)).resolve_left (Finset.mem_sdiff.mp hc).2
  have hpart₂:A∪B=T:=by
    ext c
    constructor
    · intro hc; rcases Finset.mem_union.mp hc with hh|hh <;> exact (Finset.mem_inter.mp hh).1
    · intro hc
      rcases Finset.mem_union.mp (hTU hc) with hh|hh
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hc,hh⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hc,hh⟩)
  have hdis₂:Disjoint A B:=hd.mono Finset.inter_subset_right Finset.inter_subset_right
  have hAU:A⊆U:=Finset.inter_subset_right
  have hBV:B⊆V:=Finset.inter_subset_right
  rw [←hpart,Finset.sum_union hdis,←hpart₂,Finset.sum_union hdis₂] at hpass
  have hL:=Nat.add_le_add (hlo A hAU) (hlo' B hBV)
  have hH:=Nat.add_le_add (hhi A hAU) (hhi' B hBV)
  have hh:=forced_row_target_interval p (∑ c∈F,D/c) (L A.card+L' B.card) (H A.card+H' B.card)
    ((∑ c∈A,D/c)+(∑ c∈B,D/c)) hp hL hH hpass
  have hb:=hbad A.card (Finset.card_le_card hAU) B.card (Finset.card_le_card hBV) hcounts
  simp only [Nat.add_assoc] at hh hb
  omega
#print axioms two_class_slice_row_allowed
end Erdos287
