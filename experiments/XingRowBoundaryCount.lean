import XingActualLogRowExit
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Each removed denominator has at most two neighboring added sites.
Consequently the number of disjoint rows with a direct dependency
on a specified removal pool is at most twice the pool size. -/
theorem xing_row_boundary_count (A B E I:Finset ℕ) (R:ℕ→Finset ℕ)
    (hd:∀ i∈I,∀ j∈I,i≠j→Disjoint (R i) (R j))
    (hE:∀ i∈I,∃ x∈R i,∃ y∈E,x∉A∧x∈B∧y∈A∧y∉B∧(x+1=y∨y+1=x)):
    I.card≤2*E.card := by
  let N:=E.image (fun y=>y-1) ∪ E.image (fun y=>y+1)
  have hN:∀ i∈I,∃ x∈R i,x∈N:=by
    intro i hi
    obtain ⟨x,hx,y,hy,_,_,_,_,hadj⟩:=hE i hi
    refine ⟨x,hx,?_⟩
    rcases hadj with hl|hr
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,hy,by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,hy,hr⟩)
  let f:ℕ→ℕ:=fun i=>if hi:i∈I then Classical.choose (hN i hi) else 0
  have hf:∀ i∈I,f i∈R i∧f i∈N:=by
    intro i hi
    simpa [f,hi] using Classical.choose_spec (hN i hi)
  have hcount:I.card≤N.card:=by
    apply Finset.card_le_card_of_injOn f (fun i hi=>(hf i hi).2)
    intro i hi j hj he
    by_contra hne
    exact Finset.disjoint_left.mp (hd i hi j hj hne) (hf i hi).1 (he ▸ (hf j hj).1)
  calc
    I.card≤N.card:=hcount
    _≤(E.image (fun y=>y-1)).card+(E.image (fun y=>y+1)).card:=Finset.card_union_le _ _
    _≤2*E.card:=by
      have h1:=Finset.card_image_le (s:=E) (f:=fun y=>y-1)
      have h2:=Finset.card_image_le (s:=E) (f:=fun y=>y+1)
      omega
#print axioms xing_row_boundary_count
end
end Erdos287
