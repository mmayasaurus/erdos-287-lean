import PrimeIncidenceBudget
open scoped BigOperators
/-- Above sqrt(M), disjoint row incidence implies a change confined
to one prime row has zero effect on every other such row. -/
theorem other_large_rows_unchanged (M p q : ℕ) (A B : Finset ℕ)
    (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hp2 : M<p*p) (hq2 : M<q*q)
    (hA : ∀ d∈A,0<d ∧ d≤M ∧ p∣d)
    (hB : ∀ d∈B,0<d ∧ d≤M ∧ p∣d) :
    (A.filter fun d=>q∣d)=∅ ∧ (B.filter fun d=>q∣d)=∅ := by
  constructor
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨ha,hqd⟩ := Finset.mem_filter.mp hd
    obtain ⟨hpos,hM,hpd⟩ := hA d ha
    exact hne (large_prime_unique M d p q hpos hM hp hq hp2 hq2 hpd hqd)
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨ha,hqd⟩ := Finset.mem_filter.mp hd
    obtain ⟨hpos,hM,hpd⟩ := hB d ha
    exact hne (large_prime_unique M d p q hpos hM hp hq hp2 hq2 hpd hqd)
#print axioms other_large_rows_unchanged
/-- If only the first prime row changes, all other high-prime projections
of the full selection are exactly retained. -/
theorem remote_high_row_isolation (M p q : ℕ) (S R A : Finset ℕ)
    (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hp2 : M<p*p) (hq2 : M<q*q)
    (hR : ∀ d∈R,0<d ∧ d≤M ∧ p∣d)
    (hA : ∀ d∈A,0<d ∧ d≤M ∧ p∣d) :
    (moveMask S R A).filter (fun d=>q∣d)=S.filter (fun d=>q∣d) := by
  obtain ⟨hr,ha⟩ := other_large_rows_unchanged M p q R A hp hq hne hp2 hq2 hR hA
  ext d
  simp only [moveMask,Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hs,hn⟩|ha',hq'⟩
    · exact ⟨hs,hq'⟩
    · have he : d∈A.filter fun d=>q∣d := Finset.mem_filter.mpr ⟨ha',hq'⟩
      rw [ha] at he
      exact False.elim (Finset.notMem_empty _ he)
  · rintro ⟨hs,hq'⟩
    refine ⟨Or.inl ⟨hs,?_⟩,hq'⟩
    intro h
    have he : d∈R.filter fun d=>q∣d := Finset.mem_filter.mpr ⟨h,hq'⟩
    rw [hr] at he
    exact Finset.notMem_empty _ he
#print axioms remote_high_row_isolation
