import PhaseRunCount
open scoped BigOperators
/-- Quantitative phase defects, conditional on explicit finite prime witnesses
and exceptional starts. Each good block forces a unit edge. -/
theorem quantitative_run_blocks (S I E : Finset ℕ) (a b H : ℕ)
    (hgap : ∀ i, a ≤ i → i < b → i ∈ S ∨ i+1 ∈ S)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (f g : ℕ → ℕ)
    (hf : ∀ i∈I, (¬ P i) → ∀ j < H,f i+j∈E)
    (hg : ∀ i∈I, (¬ Q i) → ∀ j < H,g i+j∈E)
    (hsep1 : ∀ i∈I,∀ k∈I,i≠k → f i+H≤f k ∨ f k+H≤f i)
    (hsep2 : ∀ i∈I,∀ k∈I,i≠k → g i+H≤g k ∨ g k+H≤g i)
    (l r : ℕ → ℕ)
    (hholes : ∀ i∈I,P i → Q i → a≤l i ∧ l i < r i ∧ r i≤b ∧
      l i∉S ∧ r i∉S ∧ (r i-l i)%2=1)
    (hsep3 : ∀ i∈I,∀ k∈I,i≠k → r i≤l k ∨ r k≤l i) :
    I.card*H≤(unitRunStarts S a b).card*H+2*E.card := by
  classical
  let A := I.filter (fun i=>¬P i)
  let B := I.filter (fun i=>¬Q i)
  let G := I.filter (fun i=>P i ∧ Q i)
  have hA := bad_block_budget A E H f
    (fun i hi j hj=>hf i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2 j hj)
    (fun i hi k hk hn=>hsep1 i (Finset.mem_filter.mp hi).1 k (Finset.mem_filter.mp hk).1 hn)
  have hB := bad_block_budget B E H g
    (fun i hi j hj=>hg i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2 j hj)
    (fun i hi k hk hn=>hsep2 i (Finset.mem_filter.mp hi).1 k (Finset.mem_filter.mp hk).1 hn)
  have hcov : I⊆A∪B∪G := by
    intro i hi
    by_cases hp:P i <;> by_cases hq:Q i <;> simp [A,B,G,hi,hp,hq]
  have hc := Finset.card_le_card hcov
  have hu := Finset.card_union_le (A∪B) G
  have hv := Finset.card_union_le A B
  have hI : I.card≤A.card+B.card+G.card := by omega
  let T := G.image (fun i=>(l i,r i))
  have hinj : Set.InjOn (fun i=>(l i,r i)) ↑G := by
    intro i hi k hk he
    by_contra hn
    obtain ⟨hiI,hiP,hiQ⟩ := Finset.mem_filter.mp (show i∈G from hi)
    obtain ⟨hkI,hkP,hkQ⟩ := Finset.mem_filter.mp (show k∈G from hk)
    have hh := (hholes i hiI hiP hiQ).2.1
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change l i=l k at h1
    change r i=r k at h2
    rcases hsep3 i hiI k hkI hn with h|h <;> omega
  have hT : ∀ z∈T,a≤z.1 ∧ z.1<z.2 ∧ z.2≤b ∧ z.1∉S ∧ z.2∉S ∧ (z.2-z.1)%2=1 := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hiI,hiP,hiQ⟩ := Finset.mem_filter.mp hi
    exact hholes i hiI hiP hiQ
  have hd : ∀ x∈T,∀ y∈T,x≠y → x.2≤y.1 ∨ y.2≤x.1 := by
    intro x hx y hy hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    exact hsep3 i (Finset.mem_filter.mp hi).1 k (Finset.mem_filter.mp hk).1
      (fun he=>hn (congrArg (fun j=>(l j,r j)) he))
  have hG := opposite_block_run_count S a b hgap T hT hd
  rw [show T.card=G.card from Finset.card_image_of_injOn hinj] at hG
  have hI' := Nat.mul_le_mul_right H hI
  have hG' := Nat.mul_le_mul_right H hG
  simp only [Nat.add_mul] at hI'
  omega
#print axioms quantitative_run_blocks
