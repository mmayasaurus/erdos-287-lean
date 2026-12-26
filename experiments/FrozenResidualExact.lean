import FrozenIndependentOptional
import FrozenComplementMap
open scoped BigOperators
/-- After isolating free sites, exact residual feasibility is an ordinary
subset sum of positive complementary divisors, with a fixed forced sum.
The frozen retained set can be arbitrary, but the full allowed set must
pass the gap test. -/
theorem isolated_residual_exact (I F T : Finset ℕ) (a b B K : ℕ)
    (hB : 0<B) (ha : 0<a) (hsmall : B<a*(a+1))
    (hI : I=Finset.Icc a b) (hFT : Disjoint F T)
    (hsub : F∪T⊆I) (hg : gapSafe (F∪T) a b)
    (hT : ∀ n∈T,a≤n ∧ n∣B) :
    ∃ R⊆T, (∃ X⊆T,gapSafe (F∪X) a b ∧
      ∑ n∈X,B/n=K) ↔ (∃ Y⊆T\R,(∑ n∈R,B/n)+(∑ n∈Y,B/n)=K) := by
  classical
  obtain ⟨R,hRT,hR⟩ := isolated_optional_gap I F T a b B hB ha hsmall hI hFT hsub hg hT
  refine ⟨R,hRT,?_⟩
  constructor
  · rintro ⟨X,hXT,hXg,hXk⟩
    have hRX := (hR X hXT).mp hXg
    refine ⟨X\R,?_,?_⟩
    · intro n hn
      exact Finset.mem_sdiff.mpr ⟨hXT (Finset.mem_sdiff.mp hn).1,(Finset.mem_sdiff.mp hn).2⟩
    · have hh := Finset.sum_sdiff (f:=fun n=>B/n) hRX
      omega
  · rintro ⟨Y,hY,hYK⟩
    have hXY : R∪Y⊆T := Finset.union_subset hRT (hY.trans Finset.sdiff_subset)
    have hd : Disjoint R Y := Finset.disjoint_left.mpr (fun n hn hy=>(Finset.mem_sdiff.mp (hY hy)).2 hn)
    refine ⟨R∪Y,hXY,(hR _ hXY).mpr Finset.subset_union_left,?_⟩
    rw [Finset.sum_union hd]
    exact hYK
#print axioms isolated_residual_exact
