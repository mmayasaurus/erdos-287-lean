import DigitReserveBudget
open scoped BigOperators
namespace Erdos287

/-- Removing blocked sites reduces every injective residue menu
by at most the number removed. The lower bound concerns distinct
residues, not just nominal candidate sites. -/
theorem blocked_menu_lower (p:ℕ) (w:ℕ→ℕ) (C F:Finset ℕ)
    (hinj:Set.InjOn (fun i:ℕ=>(w i:ZMod p)) C)
    (hnz:∀ i∈C,(w i:ZMod p)≠0) :
    C.card+1≤(digitMenu p w (C\F)).card+F.card := by
  have hsub:C\F⊆C:=Finset.sdiff_subset
  have hcard:(digitMenu p w (C\F)).card=(C\F).card+1 := by
    unfold digitMenu
    rw [Finset.card_insert_of_notMem,Finset.card_image_of_injOn (hinj.mono hsub)]
    intro h
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp h
    exact hnz i (hsub hi) he
  rw [hcard]
  have hcov:C⊆(C\F)∪F := by
    intro i hi
    by_cases hh:i∈F
    · exact Finset.mem_union_right _ hh
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hh⟩)
  have h := (Finset.card_le_card hcov).trans (Finset.card_union_le (C\F) F)
  omega
#print axioms blocked_menu_lower
end Erdos287
