import MixedBlockImplications
open scoped BigOperators
namespace Erdos287

/-- A signed block weight measures additions minus deletions. -/
def signedDelta {G : Type*} [AddCommGroup G] (A B : Finset ℕ) (w : ℕ→G) (F : Finset ℕ) : G :=
    (∑ n∈(B\A)∩F,w n)-(∑ n∈(A\B)∩F,w n)

theorem mixed_mass_change {G : Type*} [AddCommGroup G]
    (A B F : Finset ℕ) (w : ℕ→G) :
    (∑ n∈mixedMask A B F,w n)=(∑ n∈A,w n)+signedDelta A B w F := by
  classical
  let R := (B\A)∩F
  let D := (A\B)∩F
  have hD:D⊆A := Finset.inter_subset_left.trans Finset.sdiff_subset
  have hdis : Disjoint (A\D) R := Finset.disjoint_left.mpr (by
    intro n hn hr
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr).1).2 (Finset.mem_sdiff.mp hn).1)
  have hsum := Finset.sum_sdiff (f:=w) hD
  change (∑ n∈(A\D)∪R,w n)=(∑ n∈A,w n)+((∑ n∈R,w n)-(∑ n∈D,w n))
  rw [Finset.sum_union hdis,←hsum]
  abel

/-- Sites with different block labels are disjoint, and a selected
    family of labels corresponds exactly to their union. -/
theorem mixed_block_biUnion {I : Type*} [DecidableEq I]
    (A B : Finset ℕ) (label : ℕ→I) (C : Finset I) :
    mixedBlockSites A B label C=C.biUnion
      (fun i=>mixedBlockSites A B label {i}) := by
  classical
  ext n
  simp only [mixedBlockSites,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_singleton]
  constructor
  · rintro ⟨h,hi⟩
    exact ⟨label n,hi,h,rfl⟩
  · rintro ⟨i,hi,h,e⟩
    exact ⟨h,e ▸ hi⟩

theorem mixed_block_delta_zero {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (A B : Finset ℕ) (label : ℕ→I) (C : Finset I) (w:ℕ→G)
    (hz : ∀ i∈C,signedDelta A B w (mixedBlockSites A B label {i})=0) :
    signedDelta A B w (mixedBlockSites A B label C)=0 := by
  classical
  let R := B\A
  let D := A\B
  let S := (A\B)∪(B\A)
  let f := fun i=>R∩mixedBlockSites A B label {i}
  let g := fun i=>D∩mixedBlockSites A B label {i}
  have hf : R∩mixedBlockSites A B label C=C.biUnion f := by
    ext n
    simp only [f,mixedBlockSites,Finset.mem_inter,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_singleton]
    constructor
    · rintro ⟨h,hs,hi⟩
      exact ⟨label n,hi,h,hs,rfl⟩
    · rintro ⟨i,hi,h,hs,e⟩
      exact ⟨h,hs,e ▸ hi⟩
  have hg : D∩mixedBlockSites A B label C=C.biUnion g := by
    ext n
    simp only [g,mixedBlockSites,Finset.mem_inter,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_singleton]
    constructor
    · rintro ⟨h,hs,hi⟩
      exact ⟨label n,hi,h,hs,rfl⟩
    · rintro ⟨i,hi,h,hs,e⟩
      exact ⟨h,hs,e ▸ hi⟩
  have hdR : (↑C:Set I).PairwiseDisjoint f := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    have he := (Finset.mem_filter.mp (Finset.mem_inter.mp hn).2).2
    have he' := (Finset.mem_filter.mp (Finset.mem_inter.mp hn').2).2
    simp only [Finset.mem_singleton] at he he'
    exact hij (he.symm.trans he')
  have hdD : (↑C:Set I).PairwiseDisjoint g := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    have he := (Finset.mem_filter.mp (Finset.mem_inter.mp hn).2).2
    have he' := (Finset.mem_filter.mp (Finset.mem_inter.mp hn').2).2
    simp only [Finset.mem_singleton] at he he'
    exact hij (he.symm.trans he')
  change (∑ n∈R∩mixedBlockSites A B label C,w n)-
    (∑ n∈D∩mixedBlockSites A B label C,w n)=0
  rw [hf,hg,Finset.sum_biUnion hdR,Finset.sum_biUnion hdD,←Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero hz

theorem mixed_closed_blocks_pass {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (A B : Finset ℕ) (a b : ℕ) (label : ℕ→I) (C:Finset I)
    (w:ℕ→G) (t:G)
    (hA:gapSafe A a b) (hB:gapSafe B a b)
    (hAI:A⊆Finset.Icc a b) (hBI:B⊆Finset.Icc a b)
    (hbase:∑ n∈A,w n=t) (hz:∀ i∈C,signedDelta A B w (mixedBlockSites A B label {i})=0)
    (hc:EdgeClosed (blockEdge A B label) C) :
    gapSafe (mixedMask A B (mixedBlockSites A B label C)) a b ∧
    (∑ n∈mixedMask A B (mixedBlockSites A B label C),w n)=t := by
  refine ⟨(mixed_block_gap_iff A B a b label C hA hB hAI hBI).mpr hc,?_⟩
  rw [mixed_mass_change,hbase,mixed_block_delta_zero A B label C w hz,add_zero]

#print axioms mixed_mass_change
#print axioms mixed_block_biUnion
#print axioms mixed_block_delta_zero
#print axioms mixed_closed_blocks_pass
end Erdos287
