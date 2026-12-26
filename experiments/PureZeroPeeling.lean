import HighMaskMinimal
import PrimitiveZeroDecomposition
open scoped BigOperators
namespace Erdos287

/-- For any set of sites choose a smallest subset realizing its
    original residue. Its complement is zero-sum; its remaining
    subset has no nonempty zero-sum subset. -/
theorem pure_zero_peeling {G:Type*} [AddCommGroup G]
    (S:Finset ℕ) (w:ℕ→G) :
    ∃ T⊆S,(∑ n∈T,w n)=(∑ n∈S,w n) ∧
      (∑ n∈S\T,w n)=0 ∧
      ∀ H⊆T,H.Nonempty→(∑ n∈H,w n)≠0 := by
  classical
  let P := fun T:Finset ℕ=>(∑ n∈T,w n)=∑ n∈S,w n
  obtain ⟨T,hTS,hP,hmin⟩ := exists_card_min_mask (U:=S) (P:=P) ⟨S,Finset.Subset.rfl,rfl⟩
  have hsplit := Finset.sum_sdiff (f:=w) hTS
  have hzero : ∑ n∈S\T,w n=0 := by
    rw [←hP] at hsplit
    exact add_right_cancel (hsplit.trans (zero_add _).symm)
  refine ⟨T,hTS,hP,hzero,?_⟩
  intro H hH hne hz
  have hh := Finset.sum_sdiff (f:=w) hH
  rw [hz,add_zero] at hh
  have hsmall := hmin (T\H) (Finset.sdiff_subset.trans hTS) (hh.trans hP)
  rw [Finset.card_sdiff_of_subset hH] at hsmall
  have hp := Finset.card_pos.mpr hne
  have hc := Finset.card_le_card hH
  omega

/-- Peel positive and negative sides independently. Neutrality of
    their signed difference survives, and both residual sets are
    zero-sum-free separately. -/
theorem signed_pure_zero_peeling {G:Type*} [AddCommGroup G]
    (P N:Finset ℕ) (w:ℕ→G)
    (hz:(∑ n∈P,w n)=(∑ n∈N,w n)) :
    ∃ P'⊆P,∃ N'⊆N,
      (∑ n∈P\P',w n)=0 ∧ (∑ n∈N\N',w n)=0 ∧
      (∑ n∈P',w n)=(∑ n∈N',w n) ∧
      (∀ H⊆P',H.Nonempty→(∑ n∈H,w n)≠0) ∧
      (∀ H⊆N',H.Nonempty→(∑ n∈H,w n)≠0) := by
  obtain ⟨P',hP,hPsum,hPzero,hPfree⟩ := pure_zero_peeling P w
  obtain ⟨N',hN,hNsum,hNzero,hNfree⟩ := pure_zero_peeling N w
  exact ⟨P',hP,N',hN,hPzero,hNzero,hPsum.trans (hz.trans hNsum.symm),hPfree,hNfree⟩

#print axioms pure_zero_peeling
#print axioms signed_pure_zero_peeling
end Erdos287
