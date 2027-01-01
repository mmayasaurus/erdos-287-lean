import CompactPengKernelTensorRetention
import CompactPengKernelCutoffGeometry
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287.CompactPole
/-- For up to two additional coordinates, every value in the inner
rectangle is admitted on the good outer event. This is independent
of the choice of smooth cutoff satisfying the endpoint conditions. -/
theorem kernel_inner_rectangle (m r n:ℕ) (u:ℝ→ℝ) (x:Fin m→ℝ) (y:Fin r→ℝ)
    (h δ:ℝ) (hr:r≤2) (hm:m+r≤n+1)
    (hu0:∀ t≤0,u t=1) (hu1:∀ t≥1,u t=0)
    (hx:∀ i,0≤x i ∧ x i≤n) (hy:∀ i,0≤y i ∧ y i≤n)
    (hh:0≤h)
    (hgood:h*(∑ i:Fin m,x i)≤(995/1000)*δ)
    (hroom:4*h*(n+1:ℝ)≤(5/1000)*δ) :
    tensorPartition (n:=n) u (Fin.append x y) h δ=1 := by
  apply tensor_partition_eq_one u (Fin.append x y) h δ hu0 hu1
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro i; simpa using hx i
    · intro i; simpa using hy i
  · exact hh
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    have hyS : ∑ i:Fin r,y i ≤ ∑ _i:Fin r,(n:ℝ) :=
      Finset.sum_le_sum (fun i _=>(hy i).2)
    simp at hyS
    have hrc : (r:ℝ)≤2 := by exact_mod_cast hr
    have hmc : (m:ℝ)+(r:ℝ)≤(n:ℝ)+1 := by exact_mod_cast hm
    have hY := mul_le_mul_of_nonneg_left hyS hh
    have hY2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrc (Nat.cast_nonneg n)) hh
    have hM := mul_le_mul_of_nonneg_left hmc (show 0≤2*h by positivity)
    push_cast
    nlinarith

#print axioms kernel_inner_rectangle
end Erdos287.CompactPole
