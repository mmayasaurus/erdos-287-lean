import ComponentMassGrid
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Exact arithmetic: a positive component on a shared integer grid
    costs at least one quantum, so the number of components is bounded
    by the grid height. -/
theorem prime_separator_component_count {I : Type*} [DecidableEq I]
    (T : Finset I) (x : I→ℚ) (r : I→ℤ) (B : ℤ)
    (hB:0<B) (hx:∀ i∈T,0<x i)
    (hrow:∀ i∈T,IsIntegralQ ((r i:ℚ)*((B:ℚ)*x i)))
    (hcop:∀ i∈T,∀ j∈T,i≠j→IsCoprime (r i) (r j))
    (ht:∑ i∈T,x i=1) :
    (T.card:ℤ)≤B := by
  have htotal : IsIntegralQ ((B:ℚ)*(∑ i∈T,x i)) := by
    rw [ht,mul_one]
    exact ⟨B,rfl⟩
  have hBq : (0:ℚ)<B := by exact_mod_cast hB
  have hh : ∑ i∈T,1/(B:ℚ)≤∑ i∈T,x i := by
    apply Finset.sum_le_sum
    intro i hi
    exact grid_positive_minimum (B:ℚ) (x i) hBq (hx i hi)
      (component_grid_family T x r B hrow hcop htotal i hi)
  rw [ht,Finset.sum_const,nsmul_eq_mul] at hh
  have hq : (T.card:ℚ)≤B := by
    have hdiv : (T.card:ℚ)/(B:ℚ)≤1 := by simpa only [div_eq_mul_inv,mul_one,one_mul] using hh
    simpa using (div_le_iff₀ hBq).mp hdiv
  exact_mod_cast hq

/-- A bounded solution menu for each ordered component pair gives a
    total bound. This combines with the common-grid component cap
    without asserting any unproved prime-support partition exists. -/
theorem component_pair_menu_budget {I V : Type*} [DecidableEq I] [DecidableEq V]
    (T : Finset I) (C : Finset V) (f g : V→I) (B : ℕ)
    (hf:∀ v∈C,f v∈T) (hg:∀ v∈C,g v∈T)
    (hb:∀ i∈T,∀ j∈T,(C.filter (fun v=>f v=i ∧ g v=j)).card≤B) :
    C.card≤T.card*T.card*B := by
  classical
  let F := fun ij : I×I=>C.filter (fun v=>f v=ij.1 ∧ g v=ij.2)
  have he : C=(T.product T).biUnion F := by
    ext v
    simp only [Finset.mem_biUnion,Finset.mem_product,Finset.mem_filter,F]
    constructor
    · intro hv
      exact ⟨(f v,g v),Finset.mem_product.mpr ⟨hf v hv,hg v hv⟩,hv,rfl,rfl⟩
    · rintro ⟨_,_,hv,_,_⟩
      exact hv
  rw [he]
  calc
    _ ≤ ∑ ij∈T.product T,(F ij).card := Finset.card_biUnion_le
    _ ≤ ∑ _ij∈T.product T,B := Finset.sum_le_sum (fun ij hij=>
      hb ij.1 (Finset.mem_product.mp hij).1 ij.2 (Finset.mem_product.mp hij).2)
    _ = _ := by simp [Finset.card_product]

#print axioms prime_separator_component_count
#print axioms component_pair_menu_budget
end Erdos287
