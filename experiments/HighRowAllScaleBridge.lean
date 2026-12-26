import HighPrimeReductionEnd
open scoped BigOperators
/-- If a family of high tests can be refuted at all scales in a region,
every exact reciprocal solution is refuted there without needing
an analytic lifting theorem. Exact sums are a special case. -/
theorem high_test_necessary {R : Type*} [DecidableEq R]
    (rows : Finset R) (m : R→ℕ) (a b D : ℕ) (hab : a≤b) (hD : 0<D)
    (hc : (rows:Set R).Pairwise (fun i j=>IsCoprime (m i) (m j)))
    (hd : ∀ n∈Finset.Icc a b,0<n ∧ n∣D)
    (hno : ¬∃ X⊆rows.biUnion (fun r=>highSupport (Finset.Icc a b) D (m r)),
      (a∈rows.biUnion (fun r=>highSupport (Finset.Icc a b) D (m r))→a∈X) ∧
      (b∈rows.biUnion (fun r=>highSupport (Finset.Icc a b) D (m r))→b∈X) ∧
      (∀ i, a ≤ i → i < b → i∈rows.biUnion (fun r=>highSupport (Finset.Icc a b) D (m r)) →
        i+1∈rows.biUnion (fun r=>highSupport (Finset.Icc a b) D (m r)) → i∈X ∨ i+1∈X) ∧
      (∀ r∈rows,(∑ n∈X∩highSupport (Finset.Icc a b) D (m r),D/n)%(m r)=D%(m r))) :
    ¬∃ S⊆Finset.Icc a b,gapSafe S a b ∧ (∑ n∈S,(1:ℚ)/n)=1 := by
  rintro ⟨S,hS,hg,hm⟩
  have hclear : (∑ n∈S,(1:ℚ)/n)*(D:ℚ)=((∑ n∈S,D/n:ℕ):ℚ) := by
    rw [Finset.sum_mul,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hnpos,hnd⟩ := hd n (hS hn)
    have hq : (D:ℚ)/n=((D/n:ℕ):ℚ) := by
      apply (div_eq_iff (by exact_mod_cast hnpos.ne' : (n:ℚ)≠0)).2
      exact_mod_cast (Nat.div_mul_cancel hnd).symm
    calc
      _ = (D:ℚ)/n := by ring
      _ = _ := hq
  rw [hm,one_mul] at hclear
  have hsum : ∑ n∈S,D/n=D := by exact_mod_cast hclear.symm
  exact hno ((high_prime_menu_iff rows m a b D D hab hc).mp ⟨S,hS,hg,by rw [hsum]⟩)
#print axioms high_test_necessary
