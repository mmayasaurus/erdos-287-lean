import AlternatingComponentDirection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
open scoped BigOperators
namespace Erdos287

/-- If there are more independent alternating components than
equalities, the compressed coefficient map has a nonzero kernel.
This is a dimension statement for arbitrary finite families. -/
theorem component_kernel_exists (r m:ℕ) (A:Matrix (Fin r) (Fin m) ℚ)
    (h:m>r):
    ∃ v:Fin m→ℚ,v≠0 ∧ A.mulVec v=0:=by
  let f:(Fin m→ℚ)→ₗ[ℚ](Fin r→ℚ):=Matrix.mulVecLin A
  have hnot:¬Function.Injective f:=by
    intro hinj
    have hh:=LinearMap.finrank_le_finrank_of_injective hinj
    simp at hh
    omega
  have hh:LinearMap.ker f≠⊥:=by
    intro he
    exact hnot (LinearMap.ker_eq_bot.mp he)
  have hex:∃ v∈LinearMap.ker f,v≠0:=by
    by_contra! hzero
    apply hh
    ext v
    simp only [Submodule.mem_bot]
    exact ⟨fun hv=>hzero v hv,fun hv=>by rw [hv];exact Submodule.zero_mem _⟩
  obtain ⟨v,hv,hn⟩:=hex
  exact ⟨v,hn,LinearMap.mem_ker.mp hv⟩

/-- Compressed component direction preserves all original equality
rows if its component coefficients solve the compressed nullspace. -/
theorem compressed_component_direction (n r m:ℕ) (A:Fin r→Fin n→ℚ)
    (L:Fin n→Fin m→ℚ) (v:Fin m→ℚ)
    (h:∀ i,∑ k:Fin m,(∑ j:Fin n,A i j*L j k)*v k=0):
    ∀ i,∑ j:Fin n,A i j*(∑ k:Fin m,L j k*v k)=0:=by
  intro i
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul]
  exact h i

#print axioms component_kernel_exists
#print axioms compressed_component_direction
end Erdos287
