import XingEqualRowBidirectional
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Each changed disjoint equal-mass row needs a distinct addition
and a distinct removal. -/
theorem xing_disjoint_row_bidirectional (A B I:Finset ℕ) (R:ℕ→Finset ℕ)
    (hpos:∀ n∈A∪B,0<n)
    (hdis:∀ i∈I,∀ j∈I,i≠j→Disjoint (R i) (R j))
    (hmass:∀ i∈I,(∑ n∈A∩R i,(1:ℚ)/n)=∑ n∈B∩R i,(1:ℚ)/n)
    (hchanged:∀ i∈I,∃ n∈R i,¬(n∈A↔n∈B)):
    I.card≤(A\B).card∧I.card≤(B\A).card := by
  have h1:∀ i∈I,∃ x∈R i,x∈A\B:=by
    intro i hi
    obtain ⟨x,hx,hxa,hxb⟩:=(xing_equal_row_bidirectional A B (R i) hpos (hmass i hi) (hchanged i hi)).1
    exact ⟨x,hx,Finset.mem_sdiff.mpr ⟨hxa,hxb⟩⟩
  have h2:∀ i∈I,∃ x∈R i,x∈B\A:=by
    intro i hi
    obtain ⟨x,hx,hxb,hxa⟩:=(xing_equal_row_bidirectional A B (R i) hpos (hmass i hi) (hchanged i hi)).2
    exact ⟨x,hx,Finset.mem_sdiff.mpr ⟨hxb,hxa⟩⟩
  have hb (T:Finset ℕ) (h:∀ i∈I,∃ x∈R i,x∈T):I.card≤T.card:=by
    let f:ℕ→ℕ:=fun i=>if hi:i∈I then Classical.choose (h i hi) else 0
    have hf:∀ i∈I,f i∈R i∧f i∈T:=by
      intro i hi
      simpa [f,hi] using Classical.choose_spec (h i hi)
    apply Finset.card_le_card_of_injOn f (fun i hi=>(hf i hi).2)
    intro i hi j hj he
    by_contra hne
    exact Finset.disjoint_left.mp (hdis i hi j hj hne) (hf i hi).1 (he ▸ (hf j hj).1)
  exact ⟨hb _ h1,hb _ h2⟩
#print axioms xing_disjoint_row_bidirectional
end
end Erdos287
