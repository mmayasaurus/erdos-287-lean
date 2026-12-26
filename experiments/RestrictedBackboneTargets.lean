import MixedParityMask
import OddRowActualTarget
import DisjointRowRepair
import OneSidedPrimeContact
open scoped BigOperators
namespace Erdos287

/-- All even sites form a gap-valid backbone when endpoints are even.
Disjoint optional odd rows can realize arbitrary prescribed residues
without ever sacrificing the two neighbors of a removed odd prime. -/
theorem simultaneous_restricted_backbone_targets
    (I U B:Finset ℕ) (R:ℕ→Finset ℕ) (D:ℕ)
    (a M K:ℕ) (hK:K∣∑ n∈B,D/n)
    (hKR:∀ p∈I,∀ n∈R p,K∣D/n) (hU:U=Finset.Icc a M)
    (hg:gapSafe B a M) (hB:B⊆U)
    (hR:∀ p∈I,R p⊆U) (hd:∀ p∈I,∀ q∈I,p≠q→Disjoint (R p) (R q))
    (hdis:∀ p∈I,Disjoint B (R p))
    (hcov:∀ p∈I,∀ r:ZMod p,∃ T⊆R p,(∑ n∈T,((D/n:ℕ):ZMod p))=r)
    (hzero:∀ p∈I,∀ n∈I.biUnion R,n∉R p→p∣D/n) :
    ∃ A⊆U,B⊆A ∧ gapSafe A a M ∧
      K∣(∑ n∈A,D/n) ∧ ∀ p∈I,(∑ n∈A,((D/n:ℕ):ZMod p))=0 := by
  classical
  let PropRow:=fun p T=>(∑ n∈T,((D/n:ℕ):ZMod p))=-(∑ n∈B,((D/n:ℕ):ZMod p))
  obtain ⟨S,hS,hrows⟩:=disjoint_row_repair I R PropRow hd
    (fun p hp=>hcov p hp (-(∑ n∈B,((D/n:ℕ):ZMod p))))
  have hSU:S⊆U:=by
    intro n hn
    obtain ⟨p,hp,hnR⟩:=Finset.mem_biUnion.mp (hS hn)
    exact hR p hp hnR
  have hBS:Disjoint B S:=by
    apply Finset.disjoint_left.mpr
    intro n hnB hnS
    obtain ⟨p,hp,hnR⟩:=Finset.mem_biUnion.mp (hS hnS)
    exact Finset.disjoint_left.mp (hdis p hp) hnB hnR
  refine ⟨B∪S,Finset.union_subset hB hSU,Finset.subset_union_left,
    ⟨Finset.mem_union_left _ hg.1,Finset.mem_union_left _ hg.2.1,?_⟩,?_ ,?_⟩
  · intro i hi hM
    rcases hg.2.2 i hi hM with h|h
    · exact Or.inl (Finset.mem_union_left _ h)
    · exact Or.inr (Finset.mem_union_left _ h)
  · rw [Finset.sum_union hBS]
    exact dvd_add hK (Finset.dvd_sum (fun n hn=>by
      obtain ⟨p,hp,hnR⟩:=Finset.mem_biUnion.mp (hS hn)
      exact hKR p hp n hnR))
  · intro p hp
    have hpart:S∩R p ∪ S\R p=S:=by
      ext n; simp
    have hsep:Disjoint (S∩R p) (S\R p):=Finset.disjoint_left.mpr
      (fun n h₁ h₂=>(Finset.mem_sdiff.mp h₂).2 (Finset.mem_inter.mp h₁).2)
    have hz:(∑ n∈S\R p,((D/n:ℕ):ZMod p))=0:=by
      apply Finset.sum_eq_zero
      intro n hn
      obtain ⟨hns,hnot⟩:=Finset.mem_sdiff.mp hn
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      exact hzero p hp n (hS hns) hnot
    have ht:(∑ n∈S,((D/n:ℕ):ZMod p))=-(∑ n∈B,((D/n:ℕ):ZMod p)):=by
      nth_rw 1 [←hpart]
      rw [Finset.sum_union hsep,hz,add_zero]
      exact hrows p hp
    rw [Finset.sum_union hBS,ht,add_neg_cancel]
#print axioms simultaneous_restricted_backbone_targets
end Erdos287
