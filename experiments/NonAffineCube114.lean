import NonAffineMenu114
namespace NonAffineMenu114
def xorDiff (a b : Fin 64) : ℕ := a.val ^^^ b.val
def pairs : Finset (Fin 64 × Fin 64) := (menu ×ˢ menu).filter fun x=>x.1<x.2
def differences : Finset ℕ := pairs.image fun x=>xorDiff x.1 x.2
theorem pair_card : pairs.card=15 := by decide +kernel
theorem difference_card : differences.card=15 := by decide +kernel
theorem unique_xor_pairs :
    ∀ a b c d : Fin 64, a∈menu → b∈menu → c∈menu → d∈menu →
      a<b → c<d → xorDiff a b=xorDiff c d → a=c ∧ b=d := by
  have hi : Set.InjOn (fun x : Fin 64 × Fin 64 => xorDiff x.1 x.2) (↑pairs : Set (Fin 64 × Fin 64)) := by
    apply Finset.injOn_of_card_image_eq
    exact difference_card.trans pair_card.symm
  intro a b c d ha hb hc hd hab hcd he
  have h₁ : (a,b)∈pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab⟩
  have h₂ : (c,d)∈pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc,hd⟩,hcd⟩
  have h := hi h₁ h₂ he
  exact Prod.mk.inj h
#print axioms unique_xor_pairs
theorem three_pair_cover :
    menu=({0,15}:Finset (Fin 64))∪{26,35}∪{38,53} := by decide +kernel
#print axioms three_pair_cover
end NonAffineMenu114
