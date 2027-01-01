import ChenResidualPropagationBarrier
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Testing a block of free sites at once can detect a grid
obstruction missed by individual tests. Any actual selected
block pattern must satisfy the residual LCM criterion. -/
theorem residual_block_grid_allowed (V D S T A:Finset ℕ) (z:ℚ)
    (hV:∀ n∈V,0<n) (hS:S⊆V) (hD:D⊆S) (hT:T⊆V\D)
    (hA:A=S∩T) (hs:∑ n∈S,(1:ℚ)/n=z):
    residualGridAllowed (V\(T\A)) (D∪A) z := by
  have hS':S⊆V\(T\A):=by
    intro n hn
    refine Finset.mem_sdiff.mpr ⟨hS hn,?_⟩
    intro h
    obtain ⟨ht,hna⟩:=Finset.mem_sdiff.mp h
    exact hna (by rw [hA];exact Finset.mem_inter.mpr ⟨hn,ht⟩)
  have hA':A⊆S:=by rw [hA];exact Finset.inter_subset_left
  exact residualGridAllowed_sound _ _ S z (fun n hn=>hV n (Finset.mem_sdiff.mp hn).1)
    hS' (Finset.union_subset hD hA') hs

theorem residual_block_grid_forces (V D T S:Finset ℕ) (z:ℚ) (n:ℕ)
    (hV:∀ k∈V,0<k) (hS:S⊆V) (hD:D⊆S) (hT:T⊆V\D)
    (hs:∑ k∈S,(1:ℚ)/k=z)
    (hforce:∀ A⊆T,residualGridAllowed (V\(T\A)) (D∪A) z→n∈A):n∈S := by
  have h:=residual_block_grid_allowed V D S T (S∩T) z hV hS hD hT rfl hs
  exact (Finset.mem_inter.mp (hforce _ Finset.inter_subset_right h)).1

theorem residual_block_grid_excludes (V D T S:Finset ℕ) (z:ℚ)
    (hV:∀ k∈V,0<k) (hS:S⊆V) (hD:D⊆S) (hT:T⊆V\D)
    (hs:∑ k∈S,(1:ℚ)/k=z)
    (hcut:∀ A⊆T,¬residualGridAllowed (V\(T\A)) (D∪A) z):False :=
  hcut _ Finset.inter_subset_right (residual_block_grid_allowed V D S T (S∩T) z hV hS hD hT rfl hs)

#print axioms residual_block_grid_allowed
#print axioms residual_block_grid_forces
#print axioms residual_block_grid_excludes
end
end Erdos287
