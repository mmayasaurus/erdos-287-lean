import CompactPrimeFactorProduct
open scoped BigOperators
namespace Erdos287.CompactPole

/-- A finite family of all endpoint selections of arithmetic contact edges.
Selection records distinct primes, so shared contacts are charged once. -/
def coverChoices : List (ℕ × ℕ) → List (Finset ℕ)
  | [] => [∅]
  | (p,q)::es => (coverChoices es).map (insert p) ++ (coverChoices es).map (insert q)

theorem coverChoices_witness (E:List (ℕ×ℕ)) (D:ℕ)
    (h:∀ e∈E,e.1∣D ∨ e.2∣D) :
    ∃ C∈coverChoices E, ∀ p∈C,p∣D := by
  induction E with
  | nil => exact ⟨∅,by simp [coverChoices],by simp⟩
  | cons e es ih =>
    obtain ⟨C,hC,hd⟩:=ih (fun f hf=>h f (by simp [hf]))
    rcases h e (by simp) with hp|hq
    · refine ⟨insert e.1 C, ?_, ?_⟩
      · simp only [coverChoices,List.mem_append,List.mem_map]
        exact Or.inl ⟨C,hC,rfl⟩
      · intro p hp'
        rcases Finset.mem_insert.mp hp' with hh|hh
        · simpa [hh] using hp
        · exact hd p hh
    · refine ⟨insert e.2 C, ?_, ?_⟩
      · simp only [coverChoices,List.mem_append,List.mem_map]
        exact Or.inr ⟨C,hC,rfl⟩
      · intro p hp'
        rcases Finset.mem_insert.mp hp' with hh|hh
        · simpa [hh] using hq
        · exact hd p hh

theorem coverChoices_subset (E:List (ℕ×ℕ)) (V:Finset ℕ)
    (h:∀ e∈E,e.1∈V ∧ e.2∈V) :
    ∀ C∈coverChoices E,C⊆V := by
  induction E with
  | nil => simp [coverChoices]
  | cons e es ih =>
    intro C hC
    have hh:=ih (fun f hf=>h f (by simp [hf]))
    simp only [coverChoices,List.mem_append,List.mem_map] at hC
    rcases hC with ⟨B,hB,rfl⟩|⟨B,hB,rfl⟩
    · exact Finset.insert_subset_iff.mpr ⟨(h e (by simp)).1,hh B hB⟩
    · exact Finset.insert_subset_iff.mpr ⟨(h e (by simp)).2,hh B hB⟩

/-- Every cover of a contact component contributes at least its certified
minimum product to the product of actual prime divisors in that component. -/
theorem contact_cover_bound (E:List (ℕ×ℕ)) (V:Finset ℕ) (D B:ℕ)
    (h:∀ e∈E,e.1∣D ∨ e.2∣D)
    (hv:∀ e∈E,e.1∈V ∧ e.2∈V)
    (hb:∀ C∈coverChoices E,B≤∏ p∈C,p)
    (hpos:∀ p∈V,1≤p) :
    B≤∏ p∈V.filter (fun p=>p∣D),p := by
  obtain ⟨C,hC,hd⟩:=coverChoices_witness E D h
  have hsub:=coverChoices_subset E V hv C hC
  apply le_trans (hb C hC)
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    exact Finset.mem_filter.mpr ⟨hsub hp,hd p hp⟩
  · intro p hp _
    exact hpos p (Finset.mem_filter.mp hp).1

theorem distinct_primes_product_dvd (V:Finset ℕ) (D:ℕ)
    (hp:∀ p∈V,p.Prime) :
    (∏ p∈V.filter (fun p=>p∣D),p)∣D := by
  have hc:(↑(V.filter (fun p=>p∣D)):Set ℕ).Pairwise (fun p q=>IsCoprime (p:ℤ) (q:ℤ)):=by
    intro p h1 q h2 hpq
    exact Nat.Coprime.isCoprime ((Nat.coprime_primes (hp p (Finset.mem_filter.mp h1).1) (hp q (Finset.mem_filter.mp h2).1)).2 hpq)
  have hh:(∏ p∈V.filter (fun p=>p∣D),(p:ℤ))∣(D:ℤ):=
    Finset.prod_dvd_of_coprime hc (fun p h=>by exact_mod_cast (Finset.mem_filter.mp h).2)
  rw [←Nat.cast_prod] at hh
  exact_mod_cast hh

theorem grouped_contact_bound (I:Finset ℕ) (V:ℕ→Finset ℕ) (B:ℕ→ℕ) (D:ℕ)
    (hD:0<D) (hp:∀ i∈I,∀ p∈V i,p.Prime)
    (hsep:(↑I:Set ℕ).PairwiseDisjoint V)
    (hb:∀ i∈I,B i≤∏ p∈(V i).filter (fun p=>p∣D),p) :
    (∏ i∈I,B i)≤D := by
  classical
  let W:=fun i=>(V i).filter (fun p=>p∣D)
  have hW:(↑I:Set ℕ).PairwiseDisjoint W:=by
    intro i hi j hj hij
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hsep hi hj hij)
  have hprime:∀ p∈I.biUnion W,p.Prime:=by
    intro p h
    obtain ⟨i,hi,hpi⟩:=Finset.mem_biUnion.mp h
    exact hp i hi p (Finset.mem_filter.mp hpi).1
  have hd:∀ p∈I.biUnion W,p∣D:=by
    intro p h
    obtain ⟨i,hi,hpi⟩:=Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hpi).2
  have he:(I.biUnion W).filter (fun p=>p∣D)=I.biUnion W:=Finset.filter_eq_self.mpr hd
  have hh:=distinct_primes_product_dvd (I.biUnion W) D hprime
  rw [he,Finset.prod_biUnion hW] at hh
  exact le_trans (Finset.prod_le_prod hb) (Nat.le_of_dvd hD hh)

#print axioms grouped_contact_bound
#print axioms contact_cover_bound
#print axioms distinct_primes_product_dvd
end Erdos287.CompactPole
