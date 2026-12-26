import AnchorPrimeForbidden
import GapNominations
open scoped BigOperators
/-- If every adjacent pair in a gap-safe interval has exactly one retained
site, membership is constant on each parity class. -/
theorem alternating_propagate (S : Finset ℕ) (a b : ℕ)
    (h : ∀ i,a ≤ i → i+1 ≤ b → (i∈S ↔ i+1∉S)) :
    ∀ n,a+n ≤ b → (a+n∈S ↔ if n%2=0 then a∈S else a∉S) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    have hn' : a+n≤b := by omega
    have he := h (a+n) (by omega) (by omega)
    have hi := ih hn'
    have hs : a+(n+1)=a+n+1 := by omega
    rw [hs]
    by_cases hpar : n%2=0
    · have hodd : (n+1)%2≠0 := by omega
      simp [hpar] at hi
      simp [Nat.succ_eq_add_one,hodd]
      tauto
    · have heven : (n+1)%2=0 := by omega
      simp [hpar] at hi
      simp [Nat.succ_eq_add_one,heven]
      tauto
theorem opposite_holes_force_unit (S : Finset ℕ) (a b : ℕ)
    (hgap : ∀ i,a ≤ i → i < b → i∈S ∨ i+1∈S)
    (ha : a∉S) (hb : b∉S) (hpar : (b-a)%2=1) :
    ∃ i,a ≤ i ∧ i < b ∧ i∈S ∧ i+1∈S := by
  by_contra hn
  have halt : ∀ i,a ≤ i → i+1 ≤ b → (i∈S ↔ i+1∉S) := by
    intro i hai hib
    have hor := hgap i hai (by omega)
    constructor
    · intro hi hip
      exact hn ⟨i,hai,by omega,hi,hip⟩
    · intro h
      exact hor.resolve_right h
  have hle : a≤b := by omega
  have hprop := alternating_propagate S a b halt (b-a) (by omega)
  rw [show a+(b-a)=b by omega] at hprop
  have hne : (b-a)%2≠0 := by omega
  simp [hne] at hprop
  exact hb (hprop.mpr ha)
#print axioms opposite_holes_force_unit

/-- Disjoint half-open blocks containing opposite holes force at least
one distinct unit edge apiece. -/
theorem opposite_block_unit_count (S : Finset ℕ) (a b : ℕ)
    (hgap : ∀ i,a ≤ i → i < b → i∈S ∨ i+1∈S)
    (T : Finset (ℕ×ℕ))
    (hT : ∀ z∈T,a≤z.1 ∧ z.1 < z.2 ∧ z.2≤b ∧ z.1∉S ∧ z.2∉S ∧ (z.2-z.1)%2=1)
    (hd : ∀ x∈T,∀ y∈T,x≠y → x.2≤y.1 ∨ y.2≤x.1) :
    T.card≤(oneGaps S a b).card := by
  classical
  have hex : ∀ z : ↥T,∃ i,z.val.1 ≤ i ∧ i < z.val.2 ∧ i∈S ∧ i+1∈S := by
    intro z
    obtain ⟨ha,hab,hb,hn1,hn2,hp⟩ := hT z.val z.property
    exact opposite_holes_force_unit S z.val.1 z.val.2
      (fun i hi hj=>hgap i (ha.trans hi) (hj.trans_le hb)) hn1 hn2 hp
  choose f hf using hex
  let g : ↥T→ℕ := fun z=>f z+1
  have hi : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    have hsep := hd x.val x.property y.val y.property hn
    obtain ⟨ha,hb,_,_⟩ := hf x
    obtain ⟨hc,hd,_,_⟩ := hf y
    dsimp [g] at he
    omega
  have hsub : (Finset.univ.image g)⊆oneGaps S a b := by
    intro n hn
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨ha,hab,hb,_,_,_⟩ := hT z.val z.property
    obtain ⟨h1,h2,h3,h4⟩ := hf z
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [g];omega,by dsimp [g];omega⟩,h4,by simpa [g] using h3⟩
  have hh := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe] at hh
  exact hh
#print axioms opposite_block_unit_count
