import Mathlib.Tactic
open scoped BigOperators
def compactGapSafe (S : Finset ℕ) (a b : ℕ) : Prop :=
  a∈S ∧ b∈S ∧ ∀ i, a ≤ i → i < b → i∈S ∨ i+1∈S

namespace Erdos287

/-- Toggle sites already occupied with negative signs; unoccupied
sites contribute positive signs. Arbitrary initial occupancy only
translates the complete subset-residue menu. -/
theorem compact_signed_toggle_full_coverage {G:Type*} [AddCommGroup G]
    (J A:Finset ℕ) (w:ℕ→G) (hA:A⊆J)
    (hfull:∀ r:G,∃ S⊆J,∑ j∈S,w j=r) :
    ∀ r:G,∃ T⊆J,(∑ j∈T\A,w j)-(∑ j∈T∩A,w j)=r := by
  classical
  intro r
  obtain ⟨S,hS,hs⟩:=hfull (r+∑ j∈A,w j)
  let T:=(S\A)∪(A\S)
  have ht:T⊆J:=Finset.union_subset (Finset.sdiff_subset.trans hS) (Finset.sdiff_subset.trans hA)
  have he:T\A=S\A:=by ext j;simp [T];tauto
  have hf:T∩A=A\S:=by ext j;simp [T];tauto
  refine ⟨T,ht,?_⟩
  rw [he,hf]
  have h1:=Finset.sum_sdiff (f:=w) (Finset.inter_subset_left (s₁:=S) (s₂:=A))
  have h2:=Finset.sum_sdiff (f:=w) (Finset.inter_subset_left (s₁:=A) (s₂:=S))
  have h3:S\(S∩A)=S\A:=by ext j;simp
  have h4:A\(A∩S)=A\S:=by ext j;simp
  rw [h3,hs] at h1
  rw [h4,Finset.inter_comm A S] at h2
  calc
    _=(∑ j∈S\A,w j)+(∑ j∈S∩A,w j)-((∑ j∈A\S,w j)+(∑ j∈S∩A,w j)):=by abel
    _=r:=by rw [h1,h2];abel

theorem compact_signed_weight_sum {G:Type*} [AddCommGroup G] (S A:Finset ℕ) (w:ℕ→G):
    (∑ d∈S,if d∈A then -w d else w d)=
      (∑ d∈S\A,w d)-(∑ d∈S∩A,w d) := by
  classical
  let z:=fun d=>if d∈A then -w d else w d
  have hsum:=Finset.sum_sdiff (f:=z) (Finset.inter_subset_left (s₁:=S) (s₂:=A))
  have he':S\(S∩A)=S\A:=by ext d;simp
  rw [he'] at hsum
  have h1:∑ d∈S\A,z d=∑ d∈S\A,w d:=Finset.sum_congr rfl (fun d hd=>by simp [z,(Finset.mem_sdiff.mp hd).2])
  have h2:∑ d∈S∩A,z d=-(∑ d∈S∩A,w d):=by
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun d hd=>by simp [z,(Finset.mem_inter.mp hd).2])
  rw [h1,h2,←sub_eq_add_neg] at hsum
  exact hsum.symm


def compactToggleSites (S T:Finset ℕ):Finset ℕ := (S\T)∪(T\S)

theorem compact_toggle_sum_delta {G:Type*} [AddCommGroup G] (S T:Finset ℕ) (w:ℕ→G):
    (∑ d∈compactToggleSites S T,w d)=(∑ d∈S,w d)+
      ((∑ d∈T\S,w d)-(∑ d∈T∩S,w d)) := by
  classical
  have hd:Disjoint (S\T) (T\S):=Finset.disjoint_left.mpr (fun d ha hb=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1)
  have hsum:=Finset.sum_sdiff (f:=w) (Finset.inter_subset_left (s₁:=S) (s₂:=T))
  have he:S\(S∩T)=S\T:=by ext d;simp
  rw [he,Finset.inter_comm S T] at hsum
  unfold compactToggleSites
  rw [Finset.sum_union hd,←hsum]
  abel

/-- All even sites whose two odd neighbors are fixed selected can
be toggled without affecting the original gap-safe list. -/
theorem compact_gap_safe_independent_toggle (a M:ℕ) (S T:Finset ℕ)
    (hS:S⊆Finset.Icc a M) (hg:compactGapSafe S a M)
    (hT:∀ d∈T,a<d∧d<M∧d%2=0∧d-1∈S∧d+1∈S):
    compactToggleSites S T⊆Finset.Icc a M∧compactGapSafe (compactToggleSites S T) a M := by
  classical
  have hsub:T⊆Finset.Icc a M:=by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨(hT d hd).1.le,(hT d hd).2.1.le⟩
  have hkeep:∀ d∈S,d∉T→d∈compactToggleSites S T:=by
    intro d hd ht
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd,ht⟩)
  have hodd:∀ d:ℕ,d%2=1→d∉T:=fun d h hd=>by have :=(hT d hd).2.2.1;omega
  refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hS) (Finset.sdiff_subset.trans hsub),?_,?_,?_⟩
  · exact hkeep a hg.1 (fun hd=>lt_irrefl a (hT a hd).1)
  · exact hkeep M hg.2.1 (fun hd=>lt_irrefl M (hT M hd).2.1)
  · intro d hd hm
    by_cases h:d∈T
    · have hh:=hT d h
      exact Or.inr (hkeep (d+1) hh.2.2.2.2 (hodd _ (by omega)))
    · by_cases h':d+1∈T
      · have hh:=hT (d+1) h'
        have he:d+1-1=d:=by omega
        exact Or.inl (hkeep d (he ▸ hh.2.2.2.1) h)
      · exact (hg.2.2 d hd hm).imp (fun hd'=>hkeep d hd' h) (fun hd'=>hkeep (d+1) hd' h')


#print axioms compact_gap_safe_independent_toggle
#print axioms compact_signed_toggle_full_coverage
#print axioms compact_signed_weight_sum
#print axioms compact_toggle_sum_delta
end Erdos287
