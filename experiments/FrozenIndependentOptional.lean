import FrozenVariableCard
import FrozenFreeQuantum
open scoped BigOperators
/-- For a small complementary denominator, free sites are
nonadjacent. All optional sites that are not next to unavailable
sites can be removed in an arbitrary subset, with no gap coupling. -/
theorem isolated_optional_gap (I F T : Finset ℕ) (a b B : ℕ)
    (hB : 0<B) (ha : 0<a) (hsmall : B<a*(a+1))
    (hI : I=Finset.Icc a b) (hFT : Disjoint F T)
    (hsub : F∪T⊆I) (hg : gapSafe (F∪T) a b)
    (hT : ∀ n∈T,a≤n ∧ n∣B) :
    ∃ R : Finset ℕ,R⊆T ∧
      ∀ X⊆T,gapSafe (F∪X) a b ↔ R⊆X := by
  classical
  let R := T.filter (fun n=>n=a ∨ n=b ∨ (a<n ∧ n-1∉F∪T) ∨ (n<b ∧ n+1∉F∪T))
  refine ⟨R,Finset.filter_subset _ _,?_⟩
  intro X hX
  constructor
  · intro hx n hn
    obtain ⟨hnT,hnr⟩ := Finset.mem_filter.mp hn
    have hnot : n∉F := fun h=>(Finset.disjoint_left.mp hFT) h hnT
    have hmem : n∈F∪X → n∈X := fun hh=>(Finset.mem_union.mp hh).resolve_left hnot
    rcases hnr with h|h|⟨h1,h2⟩|⟨h1,h2⟩
    · exact hmem (by simpa [h] using hx.1)
    · exact hmem (by simpa [h] using hx.2.1)
    · have h3 := hx.2.2 (n-1) (by omega) (by have hnI := hsub (Finset.mem_union_right _ hnT); rw [hI] at hnI; have := (Finset.mem_Icc.mp hnI).2; omega)
      have h4 : n-1∉F∪X := fun hh=>h2 (Finset.union_subset_union (fun _ h=>h) hX hh)
      exact hmem (by simpa [show n-1+1=n by omega] using h3.resolve_left h4)
    · have h3 := hx.2.2 n (hT n hnT).1 h1
      have h4 : n+1∉F∪X := fun hh=>h2 (Finset.union_subset_union (fun _ h=>h) hX hh)
      exact hmem (h3.resolve_right h4)
  · intro hRX
    have hN : ∀ n∈T,n+1∉T := by
      intro n hn ht
      exact free_no_adjacent B a n hB ha (hT n hn).1 hsmall (hT n hn).2 (hT (n+1) ht).2
    refine ⟨?_,?_,?_⟩
    · rcases Finset.mem_union.mp hg.1 with h|h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (hRX (Finset.mem_filter.mpr ⟨h,Or.inl rfl⟩))
    · rcases Finset.mem_union.mp hg.2.1 with h|h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (hRX (Finset.mem_filter.mpr ⟨h,Or.inr (Or.inl rfl)⟩))
    · intro i hi hib
      by_cases hf:i∈F
      · exact Or.inl (Finset.mem_union_left _ hf)
      by_cases hg':i+1∈F
      · exact Or.inr (Finset.mem_union_left _ hg')
      have ht : i∈T ∨ i+1∈T := by
        rcases hg.2.2 i hi hib with h|h
        · exact Or.inl ((Finset.mem_union.mp h).resolve_left hf)
        · exact Or.inr ((Finset.mem_union.mp h).resolve_left hg')
      rcases ht with h|h
      · have hno : i+1∉F∪T := fun hh=>(Finset.mem_union.mp hh).elim hg' (hN i h)
        exact Or.inl (Finset.mem_union_right _ (hRX (Finset.mem_filter.mpr ⟨h,Or.inr (Or.inr (Or.inr ⟨hib,hno⟩))⟩)))
      · have hno : i∉F∪T := by
          intro hh
          exact (Finset.mem_union.mp hh).elim hf (fun ht=>hN i ht h)
        exact Or.inr (Finset.mem_union_right _ (hRX (Finset.mem_filter.mpr ⟨h,Or.inr (Or.inr (Or.inl ⟨by omega,by simpa using hno⟩))⟩)))
#print axioms isolated_optional_gap
