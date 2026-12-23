module
public import DefectMass
@[expose] public section
namespace Erdos287
open scoped BigOperators
open Finset

/-- Unlike the coarse constant-cost variant, this uses the exact
harmonic weight of every double-selected edge. -/
theorem exact_weighted_defect_mass_one (S U : Finset ℕ)
    (hU : ∀ i ∈ U, 0 < i)
    (hgap : ∀ i ∈ U, i∈S ∨ i+1∈S)
    (hsum : (∑ i ∈ S, (1:ℚ)/i)=1) :
    (∑ i ∈ U, (1:ℚ)/(i+1)) +
      (∑ i ∈ U.filter (fun i => i∈S ∧ i+1∈S), (1:ℚ)/(i+1)) ≤ 2 := by
  classical
  have H : ∀ i ∈ U, (1:ℚ)/(i+1) +
      (if i∈S ∧ i+1∈S then (1:ℚ)/(i+1) else 0) ≤
      (if i∈S then (1:ℚ)/i else 0) +
      (if i+1∈S then (1:ℚ)/(i+1) else 0) := by
    intro i hi
    have hp : (0:ℚ)<i := by exact_mod_cast hU i hi
    have hw : (1:ℚ)/(i+1) ≤ 1/i := one_div_le_one_div_of_le hp (by linarith)
    simp only [one_div] at hw
    rcases hgap i hi with h|h
    · by_cases h' : i+1∈S
      · simp [h,h']
        linarith
      · simp [h,h']
        exact hw
    · by_cases h' : i∈S
      · simp [h,h']
        linarith
      · simp [h,h']
  have hh := sum_le_sum H
  rw [sum_add_distrib, ← sum_filter, sum_add_distrib] at hh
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

#print axioms exact_weighted_defect_mass_one
end Erdos287
