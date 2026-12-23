module
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open scoped BigOperators
open Finset

/-- Quantitative mass inequality from double-selected edges, with
arbitrary nonnegative decreasing weights and a common lower budget. -/
theorem defect_weight_bound (S U : Finset ℕ) (w : ℕ → ℚ) (c : ℚ)
    (hw : ∀ i ∈ U, 0 ≤ w (i+1) ∧ w (i+1) ≤ w i ∧ c ≤ w i)
    (hgap : ∀ i ∈ U, i∈S ∨ i+1∈S) :
    (∑ i ∈ U, w (i+1)) +
      ((U.filter (fun i => i∈S ∧ i+1∈S)).card:ℚ)*c ≤
      (∑ i ∈ U, (if i∈S then w i else 0)) +
      (∑ i ∈ U, (if i+1∈S then w (i+1) else 0)) := by
  classical
  have H : ∀ i ∈ U, w (i+1) + (if i∈S ∧ i+1∈S then c else 0) ≤
      (if i∈S then w i else 0) + (if i+1∈S then w (i+1) else 0) := by
    intro i hi
    have hiw := hw i hi
    rcases hgap i hi with h|h
    · by_cases h' : i+1∈S
      · simp [h,h']
        linarith [hiw.2.2]
      · simp [h,h']
        exact hiw.2.1
    · by_cases h' : i∈S
      · simp [h,h']
        linarith [hiw.2.2]
      · simp [h,h']
  have hh := sum_le_sum H
  rw [sum_add_distrib, ← sum_filter, sum_add_distrib] at hh
  simpa [Finset.sum_const, nsmul_eq_mul] using hh

theorem defect_mass_bound (S U : Finset ℕ) (M : ℕ)
    (_hM : 0 < M) (hU : ∀ i ∈ U, 0 < i ∧ i < M)
    (hgap : ∀ i ∈ U, i∈S ∨ i+1∈S) :
    (∑ i ∈ U, (1:ℚ)/(i+1)) +
      ((U.filter (fun i => i∈S ∧ i+1∈S)).card:ℚ)/M ≤
      (∑ i ∈ U, (if i∈S then (1:ℚ)/i else 0)) +
      (∑ i ∈ U, (if i+1∈S then (1:ℚ)/(i+1) else 0)) := by
  classical
  have hh := defect_weight_bound S U (fun i => (1:ℚ)/i) ((1:ℚ)/M) (by
    intro i hi
    have hp : (0:ℚ)<i := by exact_mod_cast (hU i hi).1
    have hn : (i:ℚ) ≤ M := by exact_mod_cast (Nat.le_of_lt (hU i hi).2)
    have hpi : (0:ℚ)<(i:ℚ)+1 := by linarith
    refine ⟨?_, ?_, one_div_le_one_div_of_le hp hn⟩
    · push_cast
      positivity
    · push_cast
      exact one_div_le_one_div_of_le hp (by linarith)) hgap
  push_cast at hh
  simpa [div_eq_mul_inv] using hh

/-- In an actual selected set with reciprocal sum one, the two edge
charges each cost at most one. This turns the weight bound into a
global constraint on the harmonic baseline plus forced defects. -/
theorem defect_mass_one (S U : Finset ℕ) (M : ℕ)
    (hM : 0 < M) (hU : ∀ i ∈ U, 0 < i ∧ i < M)
    (hgap : ∀ i ∈ U, i∈S ∨ i+1∈S)
    (hsum : (∑ i ∈ S, (1:ℚ)/i) = 1) :
    (∑ i ∈ U, (1:ℚ)/(i+1)) +
      ((U.filter (fun i => i∈S ∧ i+1∈S)).card:ℚ)/M ≤ 2 := by
  classical
  have hh := defect_mass_bound S U M hM hU hgap
  have left : (∑ i ∈ U, if i ∈ S then (1:ℚ)/i else 0) ≤ 1 := by
    rw [← sum_filter]
    calc
      _ ≤ (∑ i ∈ S, (1:ℚ)/i) := ?_
      _ = 1 := hsum
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2)
      (fun i _ _ => by positivity)
  have right : (∑ i ∈ U, if i+1 ∈ S then (1:ℚ)/(i+1) else 0) ≤ 1 := by
    let V := U.filter (fun i => i+1 ∈ S)
    rw [← sum_filter]
    change (∑ i ∈ V, (1:ℚ)/(i+1)) ≤ 1
    have he : (∑ i ∈ V.image (fun i : ℕ => i+1), (1:ℚ)/i) =
        ∑ i ∈ V, (1:ℚ)/(i+1) := by
      rw [sum_image (g := fun i : ℕ => i+1) (fun a _ b _ e => by change a+1=b+1 at e; omega)]
      push_cast
      rfl
    rw [← he]
    calc
      _ ≤ (∑ i ∈ S, (1:ℚ)/i) := ?_
      _ = 1 := hsum
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp ha).2
    · intro i _ _
      positivity
  linarith

#print axioms defect_mass_one
#print axioms defect_weight_bound
#print axioms defect_mass_bound
end Erdos287
