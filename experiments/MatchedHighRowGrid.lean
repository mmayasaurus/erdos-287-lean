import MixedMassMatching
import ComponentMassGrid
import FrozenQuantumSum
open scoped BigOperators
namespace Erdos287

/-- A cofactor residue-neutral row (all denominators p*c) changes
    reciprocal mass by an integer multiple of 1/L when every
    cofactor divides L. Signed numerator divisibility is exact. -/
theorem cofactor_row_signed_grid (R A : Finset ℕ) (p L : ℕ)
    (hp:0<p) (hL:0<L)
    (hR:∀ c∈R,0<c ∧ c∣L) (hA:∀ c∈A,0<c ∧ c∣L)
    (hd:(p:ℤ)∣((∑ c∈A,L/c:ℕ):ℤ)-((∑ c∈R,L/c:ℕ):ℤ)) :
    ∃ k:ℤ,(L:ℚ)*((∑ c∈A,(1:ℚ)/(p*c:ℕ))-(∑ c∈R,(1:ℚ)/(p*c:ℕ)))=k := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,?_⟩
  have hpq : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  have hLq : (L:ℚ)≠0 := by exact_mod_cast hL.ne'
  have he (S : Finset ℕ) (hS:∀ c∈S,0<c ∧ c∣L) :
      (L:ℚ)*(∑ c∈S,(1:ℚ)/(p*c:ℕ))=((∑ c∈S,L/c:ℕ):ℚ)/p := by
    rw [Finset.mul_sum,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c hc
    obtain ⟨hc0,hcd⟩ := hS c hc
    have hcq : (c:ℚ)≠0 := by exact_mod_cast hc0.ne'
    have h : ((L/c:ℕ):ℚ)*(c:ℚ)=L := by exact_mod_cast Nat.div_mul_cancel hcd
    push_cast
    rw [←h]
    field_simp
  rw [mul_sub,he A hA,he R hR,←sub_div]
  apply (div_eq_iff hpq).2
  have hkq : ((∑ c∈A,L/c:ℕ):ℚ)-((∑ c∈R,L/c:ℕ):ℚ)=(p:ℚ)*(k:ℚ) := by exact_mod_cast hk
  simpa [mul_comm] using hkq

/-- Combining signed neutral changes from any number of rows keeps
    their total mass on the grid. -/
theorem sum_signed_grids {I : Type*} [DecidableEq I]
    (S : Finset I) (L : ℕ) (x : I→ℚ)
    (hx:∀ i∈S,∃ k:ℤ,(L:ℚ)*x i=k) :
    ∃ k:ℤ,(L:ℚ)*(∑ i∈S,x i)=k := by
  simpa [IsIntegralQ,Finset.mul_sum] using
    (integral_finset_sum S (fun i=>(L:ℚ)*x i) hx)

#print axioms cofactor_row_signed_grid
#print axioms sum_signed_grids
end Erdos287
