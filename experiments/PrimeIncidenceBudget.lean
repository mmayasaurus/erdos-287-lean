import PhaseBarrierCount
open scoped BigOperators
/-- Each integer at most M belongs to at most one distinct prime row p
with p*p>M. -/
theorem large_prime_unique (M d p q : ℕ) (hd : 0<d) (hM : d≤M)
    (hp : p.Prime) (hq : q.Prime) (hp2 : M<p*p) (hq2 : M<q*q)
    (hpD : p∣d) (hqD : q∣d) : p=q := by
  by_contra hne
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have hmul : p*q∣d := hcop.mul_dvd_of_dvd_of_dvd hpD hqD
  have hle := Nat.le_of_dvd hd hmul
  rcases le_total p q with h|h
  · have hh := Nat.mul_le_mul_left p h
    omega
  · have hh := Nat.mul_le_mul_right q h
    omega
#print axioms large_prime_unique
/-- Count incidence in disjoint high-prime rows for any selected class. -/
theorem large_prime_incidence (M : ℕ) (A P : Finset ℕ)
    (hA : ∀ d∈A,0<d ∧ d≤M)
    (hP : ∀ p∈P,p.Prime ∧ M<p*p) :
    (∑ p∈P,(A.filter fun d=>p∣d).card)≤A.card := by
  classical
  have hd : (↑P : Set ℕ).PairwiseDisjoint (fun p=>A.filter fun d=>p∣d) := by
    intro p hp q hq hn
    apply Finset.disjoint_left.mpr
    intro d hd1 hd2
    obtain ⟨ha,hpd⟩ := Finset.mem_filter.mp hd1
    obtain ⟨_,hqd⟩ := Finset.mem_filter.mp hd2
    exact hn (large_prime_unique M d p q (hA d ha).1 (hA d ha).2
      (hP p hp).1 (hP q hq).1 (hP p hp).2 (hP q hq).2 hpd hqd)
  rw [←Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro d hd
  obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp hd
  exact (Finset.mem_filter.mp he).1
#print axioms large_prime_incidence

/-- If many rows lack either type of site, an exact overlap bound
requires lower bounds on both classes of rich rows. -/
theorem rich_rows_overlap {P : Type*} [DecidableEq P]
    (all A B : Finset P) (hA : A⊆all) (hB : B⊆all) :
    A.card+B.card≤all.card+(A∩B).card := by
  have hu := Finset.card_le_card (Finset.union_subset hA hB)
  have hh := Finset.card_union_add_card_inter A B
  omega
#print axioms rich_rows_overlap
