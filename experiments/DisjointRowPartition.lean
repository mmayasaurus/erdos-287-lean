import PartitionPathTransfer
import HighPrimeDisjoint
open scoped BigOperators
namespace Erdos287

/-- Combine disjoint row partitions into one partition of the
difference sites. Empty blocks do not cause ambiguity. -/
theorem disjoint_row_partition {I:Type*} [DecidableEq I]
    (R:Finset I) (C:I→Finset ℕ) (P:I→Finset (Finset ℕ))
    (hd:(↑R:Set I).PairwiseDisjoint C)
    (hc:∀ i∈R,(P i).biUnion id=C i)
    (hp:∀ i∈R,(↑(P i):Set (Finset ℕ)).PairwiseDisjoint id) :
    (R.biUnion P).biUnion id=R.biUnion C ∧
    (↑(R.biUnion P):Set (Finset ℕ)).PairwiseDisjoint id := by
  classical
  have hsub : ∀ i∈R,∀ H∈P i,H⊆C i := by
    intro i hi H hH n hn
    rw [←hc i hi]
    exact Finset.mem_biUnion.mpr ⟨H,hH,hn⟩
  constructor
  · ext n
    simp only [Finset.mem_biUnion,id_eq]
    constructor
    · rintro ⟨H,⟨i,hi,hH⟩,hn⟩
      exact ⟨i,hi,hsub i hi H hH hn⟩
    · rintro ⟨i,hi,hn⟩
      rw [←hc i hi] at hn
      obtain ⟨H,hH,hn⟩ := Finset.mem_biUnion.mp hn
      exact ⟨H,⟨i,hi,hH⟩,hn⟩
  · intro H hH J hJ hne
    obtain ⟨i,hi,hHi⟩ := Finset.mem_biUnion.mp hH
    obtain ⟨j,hj,hJj⟩ := Finset.mem_biUnion.mp hJ
    by_cases h:i=j
    · subst j
      exact hp i hi hHi hJj hne
    · exact (hd hi hj h).mono (hsub i hi H hHi) (hsub j hj J hJj)

/-- Row-local neutrality transfers to the entire product of
modular tests when all weights off the row vanish. -/
theorem local_signed_delta_product {I:Type*} (G:I→Type*) [∀ i,AddCommGroup (G i)]
    (A B H C:Finset ℕ) (w:ℕ→∀ i,G i) (r:I)
    (hH:H⊆C)
    (hoff:∀ n∈C,∀ i≠r,w n i=0)
    (hz:signedDelta A B (fun n=>w n r) H=0) :
    signedDelta A B w H=0 := by
  classical
  funext i
  by_cases he:i=r
  · subst i
    simpa [signedDelta,Finset.sum_apply] using hz
  · simp only [signedDelta,Pi.sub_apply,Finset.sum_apply,Pi.zero_apply]
    have h1 : ∑ n∈(B\A)∩H,w n i=0 := by
      apply Finset.sum_eq_zero
      intro n hn
      exact hoff n (hH (Finset.mem_inter.mp hn).2) i he
    have h2 : ∑ n∈(A\B)∩H,w n i=0 := by
      apply Finset.sum_eq_zero
      intro n hn
      exact hoff n (hH (Finset.mem_inter.mp hn).2) i he
    rw [h1,h2,sub_zero]
#print axioms disjoint_row_partition
#print axioms local_signed_delta_product
end Erdos287
