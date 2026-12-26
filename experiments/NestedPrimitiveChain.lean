import NestedPrimitiveMass
open scoped BigOperators
namespace Erdos287

/-- Nested passing masks for one modular constraint decompose their
    difference into primitive zero-sum blocks. Restoring any collection
    of the blocks preserves arithmetic and gap geometry. -/
theorem nested_primitive_cube {G : Type*} [AddCommGroup G]
    (S T : Finset ℕ) (a b : ℕ) (w : ℕ→G) (t:G)
    (hST:S⊆T) (hg:gapSafe S a b)
    (hS:∑ n∈S,w n=t) (hT:∑ n∈T,w n=t) :
    ∃ P : Finset (Finset ℕ), P.biUnion id=T\S ∧
      (↑P:Set (Finset ℕ)).PairwiseDisjoint id ∧
      (∀ H∈P,primitiveZero w H) ∧
      ∀ F⊆P, gapSafe (S∪F.biUnion id) a b ∧
        (∑ n∈S∪F.biUnion id,w n)=t := by
  classical
  have hz : ∑ n∈T\S,w n=0 := by
    have h := Finset.sum_sdiff (f:=w) hST
    rw [hS,hT] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  obtain ⟨P,hP,hd,hprim⟩ := zero_partition w (T\S) hz
  refine ⟨P,hP,hd,hprim,?_⟩
  intro F hF
  let H := F.biUnion id
  have hH : H⊆T\S := by
    intro n hn
    obtain ⟨A,hA,hnA⟩ := Finset.mem_biUnion.mp hn
    rw [←hP]
    exact Finset.mem_biUnion.mpr ⟨A,hF hA,hnA⟩
  have hdis : Disjoint S H := Finset.disjoint_left.mpr (fun n hn hnH=>(Finset.mem_sdiff.mp (hH hnH)).2 hn)
  have hzero : ∑ n∈H,w n=0 := by
    dsimp [H]
    rw [Finset.sum_biUnion]
    · exact Finset.sum_eq_zero (fun A hA=>(hprim A (hF hA)).2.1)
    · intro x hx y hy hxy
      exact hd (hF hx) (hF hy) hxy
  refine ⟨⟨Finset.mem_union_left _ hg.1,Finset.mem_union_left _ hg.2.1,
    fun i hi hj=>(hg.2.2 i hi hj).imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩,?_⟩
  rw [Finset.sum_union hdis,hS,hzero,add_zero]

#print axioms nested_primitive_cube
end Erdos287
