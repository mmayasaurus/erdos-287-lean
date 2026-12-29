import SparseReserveMassControl
open scoped BigOperators
namespace Erdos287

/-- A packet can exchange several protected sites simultaneously.
Disjoint packet supports let every additive measurement transfer
as a signed sum, preserving gap safety and the high congruence. -/
theorem protected_packet_choices {I:Type*} [DecidableEq I]
    (A P:Finset ℕ) (E F:Finset I) (U V:I→Finset ℕ)
    (M B a:ℕ) (hB:B ≤ M) (ha:0 < a)
    (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M) (hpar:∀ d∈P,d%2=0)
    (hsmooth:∀ d∈P,boundedPrimePowers d B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
    (hE:∀ z∈E,U z∪V z⊆safeEvenReserve P A a M)
    (hdis:(↑E:Set I).PairwiseDisjoint (fun z=>U z∪V z))
    (hF:F⊆E):
    ∃ S⊆A,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
      ∀ (G:Type) [AddCommGroup G] (w:ℕ→G),
        (∑ d∈S,w d)=(∑ d∈A,w d)-(∑ z∈E,∑ d∈U z,w d)-
          ∑ z∈F,((∑ d∈V z,w d)-(∑ d∈U z,w d)) := by
  classical
  let f := fun z => if z∈F then V z else U z
  let T:=E.biUnion f
  have hf:∀ z∈E,f z⊆U z∪V z:=by
    intro z hz
    dsimp [f]
    split
    · exact Finset.subset_union_right
    · exact Finset.subset_union_left
  have hT:T⊆safeEvenReserve P A a M:=by
    intro d hd
    obtain ⟨z,hz,hd'⟩:=Finset.mem_biUnion.mp hd
    exact hE z hz (hf z hz hd')
  have hTA:T⊆A:=fun d hd=>(Finset.mem_filter.mp (hT hd)).2.2.2.1
  have hS:=safe_even_reserve_delete P A T M B a hB ha hA hg hP hpar hsmooth hpass hT
  refine ⟨A\T,Finset.sdiff_subset,hS.2.1,hS.2.2,?_⟩
  intro G _ w
  have hsplit:=Finset.sum_sdiff (f:=w) hTA
  have hsum:∑ d∈T,w d=(∑ z∈E,∑ d∈U z,w d)+∑ z∈F,((∑ d∈V z,w d)-(∑ d∈U z,w d)):=by
    rw [Finset.sum_biUnion (fun z hz z' hz' hne => (hdis hz hz' hne).mono (hf z hz) (hf z' hz'))]
    have he:∀ z∈E,(∑ d∈f z,w d)=(∑ d∈U z,w d)+(if z∈F then (∑ d∈V z,w d)-(∑ d∈U z,w d) else 0):=by
      intro z hz
      dsimp [f]
      split <;> simp_all
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,←Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hF]
  rw [←hsplit,hsum]
  abel

#print axioms protected_packet_choices
end Erdos287
