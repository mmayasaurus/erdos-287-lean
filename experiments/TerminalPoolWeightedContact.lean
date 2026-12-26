import ActualBandContactCount
open scoped BigOperators
namespace Erdos287

/-- Heterogeneous contact capacities: use the actual number of
multiples at each prime rather than the largest capacity for all
primes. This can be combined with dyadic or narrower pool bands. -/
theorem weighted_exception_contact {I J:Type*} [DecidableEq I] [DecidableEq J]
    (C:Finset I) (E:Finset J) (l r:I→J) (K:J→ℕ)
    (hl:∀ p∈E,(C.filter (fun i=>l i=p)).card≤K p)
    (hr:∀ p∈E,(C.filter (fun i=>r i=p)).card≤K p)
    (hlarge:2*(∑ p∈E,K p)<C.card) :
    ∃ i∈C,l i∉E ∧ r i∉E := by
  classical
  by_contra! h
  let L:=E.biUnion (fun p=>C.filter (fun i=>l i=p))
  let R:=E.biUnion (fun p=>C.filter (fun i=>r i=p))
  have hsub:C⊆L∪R := by
    intro i hi
    by_cases h1:l i∈E
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l i,h1,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩)
    · have h2:=h i hi h1
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r i,h2,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩)
  have hL:L.card≤∑ p∈E,K p:=Finset.card_biUnion_le.trans (Finset.sum_le_sum hl)
  have hR:R.card≤∑ p∈E,K p:=Finset.card_biUnion_le.trans (Finset.sum_le_sum hr)
  have hh:=(Finset.card_le_card hsub).trans (Finset.card_union_le L R)
  omega

/-- Each positive numerator pays the sum of the actual prime-row
capacities over its prime divisors; repeated exceptional labels
across numerators need only be counted once. -/
theorem weighted_exception_budget (P A:Finset ℕ) (K:ℕ→ℕ) :
    (∑ p∈possibleBadPrimes P A,K p)≤
      ∑ n∈A.filter (fun n=>0<n),∑ p∈P.filter (fun p=>p∣n),K p := by
  classical
  let E:=possibleBadPrimes P A
  let T:=(A.filter (fun n=>0<n)).biUnion (fun n=>P.filter (fun p=>p∣n))
  have he:E⊆T := by
    intro p hp
    obtain ⟨hpP,n,hn,hpos,hdiv⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨n,Finset.mem_filter.mpr ⟨hn,hpos⟩,Finset.mem_filter.mpr ⟨hpP,hdiv⟩⟩
  have hsum : ∀ U:Finset ℕ,(∑ p∈U.biUnion (fun n=>P.filter (fun p=>p∣n)),K p)≤
      ∑ n∈U,∑ p∈P.filter (fun p=>p∣n),K p := by
    intro U
    induction U using Finset.induction_on with
    | empty=>simp
    | insert n U hn ih=>
      have he:(insert n U).biUnion (fun n=>P.filter (fun p=>p∣n))=
          (P.filter (fun p=>p∣n))∪U.biUnion (fun n=>P.filter (fun p=>p∣n)) := by
        ext p
        simp only [Finset.mem_biUnion,Finset.mem_insert,Finset.mem_union]
        constructor
        · rintro ⟨j,rfl|hj,hp⟩
          · exact Or.inl hp
          · exact Or.inr ⟨j,hj,hp⟩
        · rintro (hp|⟨j,hj,hp⟩)
          · exact ⟨n,Or.inl rfl,hp⟩
          · exact ⟨j,Or.inr hj,hp⟩
      rw [he,Finset.sum_insert hn]
      let X:=P.filter (fun p=>p∣n)
      let Y:=U.biUnion (fun n=>P.filter (fun p=>p∣n))
      have hsplit:=Finset.sum_union_inter (f:=K) (s₁:=X) (s₂:=Y)
      have hnon:0≤∑ p∈X∩Y,K p:=Nat.zero_le _
      change (∑ p∈X∪Y,K p)≤(∑ p∈X,K p)+∑ n∈U,∑ p∈P.filter (fun p=>p∣n),K p
      change (∑ p∈Y,K p)≤_ at ih
      omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg he (fun _ _ _=>Nat.zero_le _)).trans (hsum _)
#print axioms weighted_exception_contact
#print axioms weighted_exception_budget
end Erdos287
