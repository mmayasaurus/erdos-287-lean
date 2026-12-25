module
public import HyperedgeIntegrality
public import Mathlib.RingTheory.Coprime.Lemmas
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- A common smooth scale S leaves coprime residual denominator budgets.
Exact total mass forces every component onto the S-grid. -/
theorem coprime_component_grid (x y : ℚ) (S a b : ℤ)
    (ha : IsIntegralQ ((a:ℚ)*((S:ℚ)*x)))
    (hb : IsIntegralQ ((b:ℚ)*((S:ℚ)*y)))
    (ht : IsIntegralQ ((S:ℚ)*(x+y)))
    (hab : IsCoprime a b) :
    IsIntegralQ ((S:ℚ)*x) := by
  apply coprime_multiplier_integrality a b ((S:ℚ)*x) hab ha
  have hh := integral_sub _ _ (integral_int_mul b _ ht) hb
  convert hh using 1 <;> ring

theorem component_grid_family {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (x : ι→ℚ) (r : ι→ℤ) (S : ℤ)
    (hrow : ∀ i∈T, IsIntegralQ ((r i:ℚ)*((S:ℚ)*x i)))
    (hcop : ∀ i∈T,∀ j∈T,i≠j→IsCoprime (r i) (r j))
    (ht : IsIntegralQ ((S:ℚ)*(∑ i∈T,x i)))
    (i : ι) (hi : i∈T) : IsIntegralQ ((S:ℚ)*x i) := by
  let B := ∏ j∈T.erase i, r j
  have hcopB : IsCoprime (r i) B := by
    apply IsCoprime.prod_right
    intro j hj
    exact hcop i hi j (Finset.mem_of_mem_erase hj) (Ne.symm (Finset.ne_of_mem_erase hj))
  have hB : IsIntegralQ ((B:ℚ)*((S:ℚ)*(∑ j∈T.erase i,x j))) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply integral_finset_sum
    intro j hj
    have hd : r j∣B := Finset.dvd_prod_of_mem r hj
    obtain ⟨k,hk⟩ := hd
    have hh := integral_int_mul k _ (hrow j (Finset.mem_of_mem_erase hj))
    have hcast : (B:ℚ)=(r j:ℚ)*(k:ℚ) := by exact_mod_cast hk
    rw [hcast]
    convert hh using 1 <;> ring
  apply coprime_component_grid (x i) (∑ j∈T.erase i,x j) S (r i) B
      (hrow i hi) hB _ hcopB
  rw [add_comm,Finset.sum_erase_add _ _ hi]
  exact ht

/-- Positive mass on an integer grid has a strict minimum:
a component with capacity below one grid quantum must be empty. -/
theorem grid_positive_minimum (S x : ℚ)
    (hS : 0<S) (hx : 0<x) (h : IsIntegralQ (S*x)) :
    1/S≤x := by
  obtain ⟨z,hz⟩ := h
  have hz0 : 0<z := by exact_mod_cast (show (0:ℚ)<z by rw [←hz]; positivity)
  have hz1 : (1:ℚ)≤z := by exact_mod_cast (show (1:ℤ)≤z by omega)
  apply (div_le_iff₀ hS).2
  rw [mul_comm x S,hz]
  exact hz1
#print axioms coprime_component_grid
#print axioms component_grid_family
#print axioms grid_positive_minimum
end Erdos287

namespace Erdos287
/-- If the common grid is positive and a component is too small for even
one grid quantum, no exact-sum assignment can give it positive mass. -/
theorem component_grid_zero_of_small (S a b : ℤ) (x y : ℚ)
    (hS : 0<S) (hx : 0≤x) (hu : x<1/(S:ℚ))
    (ha : IsIntegralQ ((a:ℚ)*((S:ℚ)*x)))
    (hb : IsIntegralQ ((b:ℚ)*((S:ℚ)*y)))
    (ht : IsIntegralQ ((S:ℚ)*(x+y))) (hab : IsCoprime a b) :
    x=0 := by
  by_contra! h
  have hxp : 0<x := lt_of_le_of_ne hx (Ne.symm h)
  have hSq : (0:ℚ)<S := by exact_mod_cast hS
  have hgrid := coprime_component_grid x y S a b ha hb ht hab
  exact (not_lt_of_ge (grid_positive_minimum _ _ hSq hxp hgrid)) hu

/-- Example: residual denominators 5 and 7 share only the smooth scale 6.
The first component mass cannot lie strictly between 0 and 1/6. -/
theorem component_grid_fixture (x y : ℚ)
    (hx : 0≤x) (hu : x<1/6)
    (h1 : IsIntegralQ (30*x)) (h2 : IsIntegralQ (42*y))
    (hs : x+y=1) : x=0 := by
  apply component_grid_zero_of_small 6 5 7 x y (by decide) hx (by norm_num;exact hu)
  · convert h1 using 1 <;> norm_num <;> ring
  · convert h2 using 1 <;> norm_num <;> ring
  · rw [hs]
    exact ⟨6,by norm_num⟩
  · exact ⟨3,-2,by norm_num⟩
#print axioms component_grid_zero_of_small
#print axioms component_grid_fixture
end Erdos287
