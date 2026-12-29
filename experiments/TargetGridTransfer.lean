import TargetGridGeometry
import TargetGridHigh
import TargetGridMenus
open scoped BigOperators
namespace Erdos287
theorem packet_base_mass (A : Finset ℕ) (Z : Finset (ℕ×ℕ)) (U V : ℕ×ℕ→Finset ℕ)
    (hU : ∀ z∈Z, U z⊆A)
    (hdis : (↑Z : Set (ℕ×ℕ)).PairwiseDisjoint (fun z=>U z∪V z)) :
    (∑ d∈A\(Z.biUnion U),(1:ℚ)/d) =
      (∑ d∈A,(1:ℚ)/d)-(∑ z∈Z,∑ d∈U z,(1:ℚ)/d) := by
  classical
  have hT : Z.biUnion U⊆A := by
    intro d hd
    obtain ⟨z,hz,hd⟩:=Finset.mem_biUnion.mp hd
    exact hU z hz hd
  have he:=Finset.sum_sdiff (f:=fun d:ℕ=>(1:ℚ)/d) hT
  have hs:(∑ d∈Z.biUnion U,(1:ℚ)/d)=∑ z∈Z,∑ d∈U z,(1:ℚ)/d:=by
    apply Finset.sum_biUnion
    intro z hz z' hz' hne
    exact (hdis hz hz' hne).mono Finset.subset_union_left Finset.subset_union_left
  rw [hs] at he
  exact eq_sub_of_add_eq he
#print axioms packet_base_mass
end Erdos287
