import ChenResidualPropagationExclusion
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Add an exact mass test after any number of grid rounds.
No enumeration is necessary when the pinned mass exceeds the
target or the surviving total mass is smaller than it. -/
theorem residual_gap_mass_exclusion (a M t:ℕ) (z:ℚ) (P:Finset ℕ×Finset ℕ)
    (hV:∀ n∈P.1,0<n)
    (hbad:let Q:=(residualGapStep a M z)^[t] P
      z<∑ n∈Q.2,(1:ℚ)/n∨(∑ n∈Q.1,(1:ℚ)/n)<z):
    ∀ S⊆P.1,P.2⊆S→gapSafe S a M→(∑ n∈S,(1:ℚ)/n)=z→False:=by
  intro S hS hD hg hs
  obtain ⟨hp,hU,hP⟩:=residual_gap_iterate_sound a M t z P S hV hS hD hg hs
  have hl:=Finset.sum_le_sum_of_subset_of_nonneg hP (f:=fun n:ℕ=>(1:ℚ)/n) (fun _ _ _=>by positivity)
  have hu:=Finset.sum_le_sum_of_subset_of_nonneg hU (f:=fun n:ℕ=>(1:ℚ)/n) (fun _ _ _=>by positivity)
  rw [hs] at hl hu
  rcases hbad with h|h
  · exact (not_lt_of_ge hl) h
  · exact (not_lt_of_ge hu) h
#print axioms residual_gap_mass_exclusion
end
end Erdos287
