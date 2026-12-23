module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace Erdos287
open scoped BigOperators
open Finset

/-- The complementary upper mass constraint. For an exact sum-one,
all independently forced omissions must fit inside the excess of the
full harmonic mass over one. -/
theorem forced_omission_mass (S U F : Finset ℕ)
    (hS : S⊆U) (hF : F⊆U) (hdis : Disjoint S F)
    (hsum : (∑ i ∈ S, (1:ℚ)/i)=1) :
    1+(∑ i ∈ F, (1:ℚ)/i) ≤ ∑ i ∈ U, (1:ℚ)/i := by
  classical
  have hu : S ∪ F ⊆ U := union_subset hS hF
  have hh : (∑ i ∈ S ∪ F, (1:ℚ)/i) ≤ ∑ i ∈ U, (1:ℚ)/i :=
    sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => by positivity)
  rwa [sum_union hdis, hsum] at hh

/-- A weighted omission bound in cleared integer arithmetic, for
arbitrary nonnegative weights. -/
theorem forced_omission_weight (S U F : Finset ℕ) (w : ℕ → ℕ)
    (hS : S⊆U) (hF : F⊆U) (hdis : Disjoint S F) (D : ℕ)
    (hsum : (∑ i ∈ S, w i)=D) :
    D+(∑ i ∈ F, w i) ≤ ∑ i ∈ U, w i := by
  classical
  have hu : S ∪ F ⊆ U := union_subset hS hF
  have hh := sum_le_sum_of_subset_of_nonneg hu (f := w) (fun i _ _ => Nat.zero_le _)
  rwa [sum_union hdis, hsum] at hh

#print axioms forced_omission_mass
#print axioms forced_omission_weight
end Erdos287
