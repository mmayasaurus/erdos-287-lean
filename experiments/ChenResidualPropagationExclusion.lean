import ChenResidualPropagationIterate
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A finite trajectory of exact residual propagation excludes
the target when its mandatory sites are outside the surviving
domain, or its remainder cannot lie on the surviving grid. -/
theorem residual_gap_iterate_exclusion (a M t:ℕ) (z:ℚ) (P:Finset ℕ×Finset ℕ)
    (hV:∀ n∈P.1,0<n)
    (hbad:let Q:=(residualGapStep a M z)^[t] P
      ¬Q.2⊆Q.1∨¬residualGridAllowed Q.1 Q.2 z):
    ∀ S⊆P.1,P.2⊆S→gapSafe S a M→(∑ n∈S,(1:ℚ)/n)=z→False:=by
  intro S hS hD hg hs
  obtain ⟨hp,hU,hP⟩:=residual_gap_iterate_sound a M t z P S hV hS hD hg hs
  rcases hbad with h|h
  · exact h (hP.trans hU)
  · exact h (residualGridAllowed_sound _ _ S z hp hU hP hs)

#print axioms residual_gap_iterate_exclusion
end
end Erdos287
