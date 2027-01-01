import ChenResidualBlockGrid
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Block masks can be checked using one natural-number modular
condition rather than constructing the residual rational anew,
when the common numerator of the target remainder is nonnegative. -/
theorem residual_block_integer_necessary (V D T A:Finset ℕ) (z:ℚ) (C N:ℕ)
    (hT:T⊆V\D) (hA:A⊆T) (hC:0<C)
    (hG:0<((V\D)\T).lcm id)
    (hGC:((V\D)\T).lcm id∣C)
    (hclear:z-(∑ n∈D,(1:ℚ)/n)-∑ n∈A,(1:ℚ)/n=(N:ℚ)/C)
    (h:residualGridAllowed (V\(T\A)) (D∪A) z):
    C/((V\D)\T).lcm id∣N := by
  have hd:=(residual_block_grid_iff V D T A z hT hA).mp h
  rw [hclear] at hd
  exact CompactPole.grid_numerator_divisibility N C _ hC hG hGC hd

#print axioms residual_block_integer_necessary
end
end Erdos287
