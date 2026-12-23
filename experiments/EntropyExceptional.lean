module
public import NumeratorCompression
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- All the distinct primes in a finite set dividing a positive integer
    divide it jointly. -/
theorem prime_product_dvd (ps : Finset Nat) (N : Nat)
    (hp : ∀ p∈ps,p.Prime) (hd : ∀ p∈ps,p∣N) :
    (∏ p∈ps,p)∣N := by
  classical
  induction ps using Finset.induction_on with
  | empty => simp
  | @insert p ps hn ih =>
    rw [Finset.prod_insert hn]
    have hpp := hp p (Finset.mem_insert_self _ _)
    have hcop : p.Coprime (∏ q∈ps,q) := by
      apply hpp.coprime_iff_not_dvd.mpr
      intro h
      have aux : ∀ t : Finset Nat, p∣(∏ q∈t,q) → ∃ q∈t,p∣q := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp [hpp.ne_one]
        | @insert q t hqt iht =>
          rw [Finset.prod_insert hqt]
          intro h
          rcases hpp.dvd_mul.mp h with h|h
          · exact ⟨q,Finset.mem_insert_self _ _,h⟩
          · obtain ⟨a,ha,hpa⟩ := iht h
            exact ⟨a,Finset.mem_insert_of_mem ha,hpa⟩
      obtain ⟨q,hq,hdq⟩ := aux ps h
      have hqq := hp q (Finset.mem_insert_of_mem hq)
      rcases (Nat.dvd_prime hqq).mp hdq with h|h
      · exact hpp.ne_one h
      · exact hn (by simpa [h] using hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (hd p (Finset.mem_insert_self _ _))
      (ih (fun q hq=>hp q (Finset.mem_insert_of_mem hq))
        (fun q hq=>hd q (Finset.mem_insert_of_mem hq)))

/-- A cleared numerator below T^r has fewer than r distinct prime divisors
    at least T. Unlike the square bound this permits very large menus. -/
theorem large_prime_divisor_count (ps : Finset Nat) (N T r : Nat)
    (hT : 1≤T) (hN : 0<N) (hbound : N<T^r)
    (hp : ∀ p∈ps,p.Prime ∧ T≤p ∧ p∣N) : ps.card<r := by
  have hd := prime_product_dvd ps N (fun p h=> (hp p h).1) (fun p h=>(hp p h).2.2)
  have hle := Nat.le_of_dvd hN hd
  have hprod : T^ps.card ≤ ∏ p∈ps,p := by
    -- product comparison
    exact Finset.pow_card_le_prod ps id T (fun p h=> (hp p h).2.1)
  by_contra! h
  have hh := Nat.pow_le_pow_right hT h
  omega

/-- Union over distinct numerators; count witnesses with multiplicity r-1
    rather than requiring the previous square bound. -/
theorem exceptional_prime_entropy_bound (cs ps : Finset Nat) (w : Nat→Nat)
    (T r : Nat) (hT : 1≤T)
    (hnums : ∀ s⊆cs,s.Nonempty → 0<∑ j∈s,w j ∧ (∑ j∈s,w j)<T^r)
    (hbad : ∀ p∈ps,p.Prime ∧ T≤p ∧
       ∃ s∈cs.powerset,s.Nonempty ∧ p∣(∑ j∈s,w j)) :
    ps.card≤(possibleSums cs w).card*(r-1) := by
  classical
  let A := (possibleSums cs w).erase 0
  let f := fun n => ps.filter (fun p=>p∣n)
  have hsub : ps⊆A.biUnion f := by
    intro p hp
    obtain ⟨s,hs,hne,hd⟩ := (hbad p hp).2.2
    have hx := hnums s (Finset.mem_powerset.mp hs) hne
    apply Finset.mem_biUnion.mpr
    refine ⟨∑ j∈s,w j,Finset.mem_erase.mpr ⟨by omega,Finset.mem_image.mpr ⟨s,hs,rfl⟩⟩,?_⟩
    exact Finset.mem_filter.mpr ⟨hp,hd⟩
  have hcard : ∀ n∈A,(f n).card≤r-1 := by
    intro n hn
    have hne := (Finset.mem_erase.mp hn).1
    obtain ⟨s,hs,he⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hn).2
    have hsne : s.Nonempty := by
      by_contra! h
      have hz := h
      simp [hz] at he
      exact hne he.symm
    have hb := hnums s (Finset.mem_powerset.mp hs) hsne
    rw [he] at hb
    have hlt := large_prime_divisor_count (f n) n T r hT hb.1 hb.2 (by
      intro p hp
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
      exact ⟨(hbad p h1).1,(hbad p h1).2.1,h2⟩)
    omega
  calc
    ps.card ≤ (A.biUnion f).card := Finset.card_le_card hsub
    _ ≤ ∑ n∈A,(f n).card := Finset.card_biUnion_le
    _ ≤ ∑ _n∈A,(r-1) := Finset.sum_le_sum hcard
    _ = A.card*(r-1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset _ _))

/-- Smooth-denominator rows all lie on a bounded integer grid, while the
    other rows are handled by the existing product-of-counts inequality. -/
theorem subset_sum_grid_bound (cs : Finset Nat) (w : Nat→Nat) :
    (possibleSums cs w).card≤(∑ j∈cs,w j)+1 := by
  classical
  rw [← Finset.card_range ((∑ j∈cs,w j)+1)]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hn
  apply Finset.mem_range.mpr
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powerset.mp hs) (fun i hi hni => Nat.zero_le (w i))
  omega

theorem split_grid_entropy_bound (smooth : Finset Nat) (rows : List (Finset Nat))
    (w v : Nat→Nat) (C : Nat) (hscale : ∀ j∈smooth,w j=C*v j) :
    (possibleSums (smooth∪rows.foldr (·∪·) ∅) w).card≤
      ((∑ j∈smooth,v j)+1)*(rows.map (fun b=>(possibleSums b w).card)).prod := by
  have he : possibleSums smooth w=possibleSums smooth (fun j=>C*v j) := by
    unfold possibleSums
    apply Finset.image_congr
    intro s hs
    exact Finset.sum_congr rfl (fun j hj=>hscale j (Finset.mem_powerset.mp hs hj))
  have hs : (possibleSums smooth w).card≤(∑ j∈smooth,v j)+1 := by
    rw [he]
    exact (scaled_sum_count smooth v C).trans (subset_sum_grid_bound smooth v)
  exact (possible_sums_union _ _ _).trans (Nat.mul_le_mul hs (possible_sums_list_union rows w))


/-- Application directly to a putative unit-fraction representation:
    every occupied large prime uses one common cofactor menu. -/
theorem occupied_prime_rows_entropy_bound (xs : List Nat) (cs ps : Finset Nat)
    (A T r : Nat) (hT : 1≤T)
    (hpos : ∀ d∈xs,0<d) (hn : xs.Nodup) (he : numer xs=denom xs)
    (hp : ∀ p∈ps,p.Prime ∧ T≤p)
    (hmenu : ∀ p∈ps, ∀ d∈xs,p∣d → d/p∈cs)
    (hweights : ∀ c∈cs,c∣A)
    (hnums : ∀ s⊆cs,s.Nonempty → 0<∑ c∈s,A/c ∧ (∑ c∈s,A/c)<T^r) :
    (ps.filter (fun p=>xs.any (fun d=>decide (p∣d)))).card ≤
      (possibleSums cs (fun c=>A/c)).card*(r-1) := by
  classical
  apply exceptional_prime_entropy_bound cs _ (fun c=> A/c) T r hT hnums
  intro p hp'
  have hm := Finset.mem_filter.mp hp'
  refine ⟨(hp p hm.1).1,(hp p hm.1).2,?_⟩
  apply occupied_row_exception p 0 A xs cs (hp p hm.1).1 hpos hn he
  · simpa using hmenu p hm.1
  · exact hweights
  · simpa [List.any_eq_true] using hm.2

#print axioms occupied_prime_rows_entropy_bound

#print axioms prime_product_dvd
#print axioms large_prime_divisor_count
#print axioms exceptional_prime_entropy_bound
#print axioms subset_sum_grid_bound
#print axioms split_grid_entropy_bound
end Erdos287
