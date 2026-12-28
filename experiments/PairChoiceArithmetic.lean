import MixedPairDigit
import SparseReservePairMassSupported
open scoped BigOperators
namespace Erdos287
/-- The pair-choice construction controls all additive measurements,
not only reciprocal mass. One member of each pair is omitted. -/
theorem safe_pair_choice_arithmetic (A P:Finset ℕ) (E F:Finset (ℕ×ℕ)) (M B a:ℕ)
    (hB:B≤M) (ha:0<a) (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M) (hpar:∀ d∈P,d%2=0)
    (hsmooth:∀ d∈P,boundedPrimePowers d B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
    (hE:∀ z∈E,z.1∈safeEvenReserve P A a M∧z.2∈safeEvenReserve P A a M)
    (hdis:(↑E:Set (ℕ×ℕ)).PairwiseDisjoint (fun z=>({z.1,z.2}:Finset ℕ)))
    (hF:F⊆E):
    ∃ S⊆A,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
      A \ S ⊆ pairVertices E ∧
      ∀ (G:Type) [AddCommGroup G] (w:ℕ→G),
        (∑ d∈S,w d)=(∑ d∈A,w d)-(∑ z∈E,w z.2)-∑ z∈F,(w z.1-w z.2) := by
  classical
  let f:ℕ×ℕ→ℕ:=fun z=>if z∈F then z.1 else z.2
  let T:=E.image f
  have hmem:∀ z∈E,f z∈({z.1,z.2}:Finset ℕ):=by intro z hz;dsimp [f];split <;> simp
  have hinj:Set.InjOn f E:=by
    intro z hz w hw he
    by_contra hne
    exact (Finset.disjoint_left.mp (hdis hz hw hne)) (hmem z hz) (he ▸ hmem w hw)
  have hT:T⊆safeEvenReserve P A a M:=by
    intro d hd
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hd
    dsimp [f];split
    · exact (hE z hz).1
    · exact (hE z hz).2
  have hTA:T⊆A:=fun d hd=>(Finset.mem_filter.mp (hT hd)).2.2.2.1
  have hS:=safe_even_reserve_delete P A T M B a hB ha hA hg hP hpar hsmooth hpass hT
  refine ⟨A\T,Finset.sdiff_subset,hS.2.1,hS.2.2,?_,?_⟩
  · intro d hd
    have hdT:d∈T:=by
      by_contra hnot
      exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hd).1,hnot⟩)
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hdT
    exact Finset.mem_biUnion.mpr ⟨z,hz,hmem z hz⟩
  intro G _ w
  have hsplit:=Finset.sum_sdiff (f:=w) hTA
  have hsum:∑ d∈T,w d=(∑ z∈E,w z.2)+∑ z∈F,(w z.1-w z.2):=by
    rw [Finset.sum_image hinj]
    have he:∀ z∈E,w (f z)=w z.2+(if z∈F then w z.1-w z.2 else 0):=by
      intro z hz
      dsimp [f];split <;> abel
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,←Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hF]
  rw [←hsplit,hsum]
  abel
#print axioms safe_pair_choice_arithmetic
end Erdos287
