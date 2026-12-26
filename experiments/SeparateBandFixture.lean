import ActualSeparateBand
open scoped BigOperators
namespace Erdos287

/-- The full common pool [1,5] allows an exceptional prime, while
the separate pools [2,5] and [1,3] eliminate their respective rows. -/
theorem separate_band_22_89_exceptions :
    (possibleBadPrimes {17,23} (numeratorValues (Finset.Icc 1 5) 60)).Nonempty ∧
    possibleBadPrimes {17} (numeratorValues (Finset.Icc 2 5) 60)=∅ ∧
    possibleBadPrimes {23} (numeratorValues (Finset.Icc 1 3) 6)=∅ := by
  decide +kernel

theorem separate_band_22_89 (A:Finset ℕ)
    (hA:A⊆Finset.Icc 22 89) (hg:gapSafe A 22 89)
    (hp:(∑ n∈A,Nat.lcmUpto 89/n)%17=0)
    (hq:(∑ n∈A,Nat.lcmUpto 89/n)%23=0) : False := by
  letI:Fact (Nat.Prime 17):=⟨by decide +kernel⟩
  letI:Fact (Nat.Prime 23):=⟨by decide +kernel⟩
  have hA':∀ n∈A,22≤n ∧ n≤89:=fun n hn=>Finset.mem_Icc.mp (hA hn)
  have hA'':∀ n∈A,0<n ∧ n≤89:=fun n hn=>⟨by have :=(hA' n hn).1; omega,(hA' n hn).2⟩
  have hn₁:68∉A:=by
    intro h
    have hh:=common_pool_retained_exception A (Finset.Icc 2 5) {17} 89 17 60 (by simp) (by decide) (by decide)
      hA'' (common_endpoint_cofactors A 22 89 17 17 17 (by decide) (by decide) (by decide) (by decide) hA')
      (by decide) (by decide +kernel) hp
      ⟨4,(ordinary_row_image_mem A 17 4 (by decide)).mpr h⟩
    rw [separate_band_22_89_exceptions.2.1] at hh
    exact Finset.notMem_empty _ hh
  have hn₂:69∉A:=by
    intro h
    have hh:=common_pool_retained_exception A (Finset.Icc 1 3) {23} 89 23 6 (by simp) (by decide) (by decide)
      hA'' (common_endpoint_cofactors A 22 89 23 23 23 (by decide) (by decide) (by decide) (by decide) hA')
      (by decide) (by decide +kernel) hq
      ⟨3,(ordinary_row_image_mem A 23 3 (by decide)).mpr h⟩
    rw [separate_band_22_89_exceptions.2.2] at hh
    exact Finset.notMem_empty _ hh
  exact (hg.2.2 68 (by decide) (by decide)).elim hn₁ hn₂
#print axioms separate_band_22_89_exceptions
#print axioms separate_band_22_89
end Erdos287
