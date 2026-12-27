import IntegerLatticeMaskFixture
open scoped BigOperators
namespace Erdos287

/-- A common integer scale turns exact rational row mass equality into
an integer lattice test, even for signed differences. -/
theorem integer_lattice_rational_bridge {ι:Type*} [DecidableEq ι]
    (J:Finset ι) (m:ι→Finset ℤ) (r x:ι→ℤ) (C:ℕ) (t:ℤ)
    (hC:0<C) (hx:∀ i∈J,x i∈m i)
    (hs:∑ j∈J,(x j:ℚ)/(C:ℚ)=(t:ℚ)/(C:ℚ)) (i:ι) (hi:i∈J) :
    x i∈integerLatticePrune J m r t i := by
  apply integer_lattice_safe J m r x t hx _ i hi
  rw [←Finset.sum_div] at hs
  have he:(∑ j∈J,(x j:ℚ))=(t:ℚ):=by
    exact (div_left_inj' (by positivity : (C:ℚ)≠0)).mp hs
  exact_mod_cast he

theorem fixture_rational_exclusion (x:ℕ→ℤ)
    (hx:∀ i∈latticeFixtureRows,x i∈latticeFixtureMenu i)
    (hs:∑ j∈latticeFixtureRows,(x j:ℚ)/537490590=226136250/537490590):False:=by
  apply fixture_combined_exclusion x hx
  rw [←Finset.sum_div] at hs
  have he:(∑ j∈latticeFixtureRows,(x j:ℚ))=(226136250:ℚ):=by linarith
  exact_mod_cast he

#print axioms integer_lattice_rational_bridge
#print axioms fixture_rational_exclusion
end Erdos287
