import ChenResidualBlockBarrier
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- The complement grid is independent of the chosen block mask.
Compute it once and reuse it for every subset of the block. -/
theorem residual_block_grid_iff (V D T A:Finset ℕ) (z:ℚ)
    (hT:T⊆V\D) (hA:A⊆T):
    residualGridAllowed (V\(T\A)) (D∪A) z ↔
      (z-(∑ n∈D,(1:ℚ)/n)-∑ n∈A,(1:ℚ)/n).den∣((V\D)\T).lcm id := by
  let R:=V\D
  have hR:(V\(T\A))\(D∪A)=R\T:=by
    ext n
    simp only [R,Finset.mem_sdiff,Finset.mem_union]
    constructor
    · rintro ⟨⟨hV,hnt⟩,hnd⟩
      exact ⟨⟨hV,fun hd=>hnd (Or.inl hd)⟩,fun ht=>hnt ⟨ht,fun ha=>hnd (Or.inr ha)⟩⟩
    · rintro ⟨⟨hv,hd⟩,ht⟩
      exact ⟨⟨hv,fun h=>ht h.1⟩,fun h=>h.elim hd (fun ha=>ht (hA ha))⟩
  have hAD:Disjoint D A:=by
    apply Finset.disjoint_left.mpr
    exact fun n hd ha=>(Finset.mem_sdiff.mp (hT (hA ha))).2 hd
  unfold residualGridAllowed
  rw [hR,Finset.sum_union hAD,show z-((∑ n∈D,(1:ℚ)/n)+(∑ n∈A,(1:ℚ)/n))=(z-∑ n∈D,(1:ℚ)/n)-(∑ n∈A,(1:ℚ)/n) by ring]

#print axioms residual_block_grid_iff
end
end Erdos287
