module
public import CompactListRowBound
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open Finset
/-- A weighted budget over an arbitrary finite disjoint family.
The proof abstracts away the actual interval and prime sizes. -/
theorem disjoint_weighted_budget (I S : Finset Nat) (R : Nat→Finset Nat)
    (w U : Nat→Nat) (H : Nat)
    (hp : ∀ i∈I,∀ j∈I,i≠j → Disjoint (R i) (R j))
    (hb : ∀ i∈I,∑ d∈R i∩S,w d≤U i)
    (hrest : ∑ d∈S\I.biUnion R,w d≤H) :
    (∑ d∈S,w d)≤H+(∑ i∈I,U i) := by
  classical
  let Q := fun i=>R i∩S
  have hQ : ∀ i∈I,∀ j∈I,i≠j→Disjoint (Q i) (Q j) := by
    intro i hi j hj hn
    exact (hp i hi j hj hn).mono inter_subset_left inter_subset_left
  have hU : I.biUnion Q = S∩I.biUnion R := by
    ext x
    simp only [Q,mem_biUnion,mem_inter]
    constructor
    · rintro ⟨i,hi,hr,hs⟩;exact ⟨hs,i,hi,hr⟩
    · rintro ⟨hs,i,hi,hr⟩;exact ⟨i,hi,hr,hs⟩
  have hsum : (∑ d∈I.biUnion Q,w d)=∑ i∈I,∑ d∈Q i,w d := by
    exact sum_biUnion hQ
  have hbound : (∑ d∈I.biUnion Q,w d)≤∑ i∈I,U i := by
    rw [hsum];exact sum_le_sum hb
  rw [hU] at hbound
  have hd : Disjoint (S\I.biUnion R) (S∩I.biUnion R) := by
    exact disjoint_left.mpr (fun x hx hy=>(mem_sdiff.mp hx).2 (mem_inter.mp hy).2)
  have hjoin : (S\I.biUnion R)∪(S∩I.biUnion R)=S := by ext x; simp
  rw [←hjoin,sum_union hd]
  exact Nat.add_le_add hrest hbound
#print axioms disjoint_weighted_budget
end Erdos287
