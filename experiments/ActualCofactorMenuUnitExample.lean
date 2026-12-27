import UnitStepCriterion
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- A small exact illustration of the distinction between clearing
denominator saturation and integral numerator-step saturation. -/
def unitExampleJ:Finset ℕ := Finset.Icc 1 7
def unitExampleWeight (j:ℕ):ℤ := (420/j:ℕ)

theorem unitExample_clearing : unitExampleJ.lcm id=420 := by decide +kernel
theorem unitExample_step :
    integerDifferenceStep (normalizedNumeratorMenu unitExampleJ unitExampleWeight 0 11) 0=1 := by decide +kernel

/-- Full normalized numerator lattice does not assert every numerator
attainable. This particular target is within the envelope but absent. -/
theorem unitExample_hole :
    1∉normalizedNumeratorMenu unitExampleJ unitExampleWeight 0 11 := by decide +kernel
theorem unitExample_nontrivial :
    ∃ y∈normalizedNumeratorMenu unitExampleJ unitExampleWeight 0 11,1<y := by
  -- Witness explicit menu value produced by two or more cofactors.
  have h: (normalizedNumeratorMenu unitExampleJ unitExampleWeight 0 11).filter (fun y=>1<y) ≠ ∅ := by decide +kernel
  obtain ⟨y,hy⟩:=Finset.nonempty_iff_ne_empty.mpr h
  exact ⟨y,(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩

#print axioms unitExample_step
#print axioms unitExample_hole
#print axioms unitExample_nontrivial
end Erdos287
