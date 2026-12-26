import HighPrimeDisjoint
open scoped BigOperators
/-- A product-modulus support is exactly the union of its coprime
factor supports. Therefore the selected high-site mask satisfies one
local sum per prime-power row, with no other arithmetic coupling. -/
theorem high_support_product_eq {R : Type*} [DecidableEq R]
    (rows : Finset R) (m : R→ℕ) (I : Finset ℕ) (D : ℕ)
    (hc : (rows:Set R).Pairwise (fun i j=>IsCoprime (m i) (m j))) :
    highSupport I D (∏ r∈rows,m r)=rows.biUnion (fun r=>highSupport I D (m r)) := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨hnI,hn⟩ := Finset.mem_filter.mp hn
    by_contra h
    apply hn
    apply Finset.prod_dvd_of_coprime hc
    intro r hr
    by_contra hd
    exact h (Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨hnI,hd⟩⟩)
  · intro hn
    obtain ⟨r,hr,h⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hnI,hd⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hnI,fun hh=>hd ((Finset.dvd_prod_of_mem m hr).trans hh)⟩
#print axioms high_support_product_eq

/-- Local row equalities imply the global high congruence and vice
versa. Integer differences avoid any assumption on the sign of the
target discrepancy. -/
theorem high_product_rows_iff {R : Type*} [DecidableEq R]
    (rows : Finset R) (m : R→ℕ) (I X : Finset ℕ) (D K : ℕ)
    (hc : (rows:Set R).Pairwise (fun i j=>IsCoprime (m i) (m j)))
    (hX : X⊆I) :
    ((∑ n∈X,D/n)% (∏ r∈rows,m r)=K%(∏ r∈rows,m r)) ↔
      (∀ r∈rows,(∑ n∈X∩highSupport I D (m r),D/n)%(m r)=K%(m r)) := by
  classical
  let A := ∑ n∈X,D/n
  have hlocal (r : R) : (∑ n∈X∩highSupport I D (m r),D/n)%(m r)=A%(m r) := by
    apply frozen_product_preserves I (X∩highSupport I D (m r)) X D (m r) (Finset.inter_subset_left.trans hX) hX
    simp [highSupport,Finset.inter_assoc]
  constructor
  · intro h r hr
    rw [hlocal]
    exact (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem m hr) h)
  · intro h
    have hDvd : (∏ r∈rows,m r)∣ (max A K-min A K) := by
      apply Finset.prod_dvd_of_coprime hc
      intro r hr
      have he := h r hr
      rw [hlocal] at he
      by_cases hak:A≤K
      · rw [max_eq_right hak,min_eq_left hak]
        exact (Nat.modEq_iff_dvd' hak).mp he
      · have hk:A≥K := by omega
        rw [max_eq_left hk,min_eq_right hk]
        exact (Nat.modEq_iff_dvd' hk).mp he.symm
    by_cases hak:A≤K
    · rw [max_eq_right hak,min_eq_left hak] at hDvd
      exact (Nat.modEq_iff_dvd' hak).mpr hDvd
    · have hk:A≥K := by omega
      rw [max_eq_left hk,min_eq_right hk] at hDvd
      exact ((Nat.modEq_iff_dvd' hk).mpr hDvd).symm
#print axioms high_product_rows_iff
