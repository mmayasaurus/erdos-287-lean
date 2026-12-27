import IntegerLatticeEnvelope
open scoped BigOperators
namespace Erdos287

def latticeFixtureRows : Finset ℕ := {0,1,2}
def latticeFixtureMenu (i:ℕ) : Finset ℤ :=
  if i=0 then {15356874,9110010,13781810}
  else if i=1 then {11435970,198169790,7570290}
  else {12608890,18515380,5906490}
def latticeFixtureLo (i:ℕ) : ℤ :=
  if i=0 then 9110010 else if i=1 then 7570290 else 5906490
def latticeFixtureHi (i:ℕ) : ℤ :=
  if i=0 then 15356874 else if i=1 then 198169790 else 18515380
def latticeFixtureTarget : ℤ := 226136250

theorem fixture_lower (i:ℕ) (hi:i∈latticeFixtureRows) (x:ℤ) (hx:x∈latticeFixtureMenu i) :
    latticeFixtureLo i≤x := by
  have h:i=0∨i=1∨i=2:=by simpa [latticeFixtureRows] using hi
  rcases h with rfl|rfl|rfl <;> simp [latticeFixtureMenu,latticeFixtureLo] at hx ⊢ <;> omega

theorem fixture_upper (i:ℕ) (hi:i∈latticeFixtureRows) (x:ℤ) (hx:x∈latticeFixtureMenu i) :
    x≤latticeFixtureHi i := by
  have h:i=0∨i=1∨i=2:=by simpa [latticeFixtureRows] using hi
  rcases h with rfl|rfl|rfl <;> simp [latticeFixtureMenu,latticeFixtureHi] at hx ⊢ <;> omega

theorem fixture_lattice_alone :
    integerLatticePrune latticeFixtureRows latticeFixtureMenu latticeFixtureLo latticeFixtureTarget 2 =
      {12608890,5906490} := by decide +kernel

theorem fixture_envelope_alone :
    (latticeFixtureMenu 2).filter (fun x=>
      (∑ j∈latticeFixtureRows.erase 2,latticeFixtureLo j)≤latticeFixtureTarget-x ∧
      latticeFixtureTarget-x≤∑ j∈latticeFixtureRows.erase 2,latticeFixtureHi j)={18515380}:=by decide +kernel

theorem fixture_joint_empty :
    integerEnvelopePrune latticeFixtureRows latticeFixtureMenu latticeFixtureLo latticeFixtureLo
      latticeFixtureHi latticeFixtureTarget 2=∅:=by decide +kernel

theorem fixture_combined_exclusion (x:ℕ→ℤ) (hx:∀ j∈latticeFixtureRows,x j∈latticeFixtureMenu j)
    (hs:∑ j∈latticeFixtureRows,x j=latticeFixtureTarget):False:=by
  have h:=integer_envelope_safe _ _ latticeFixtureLo x latticeFixtureLo latticeFixtureHi
    _ hx hs fixture_lower fixture_upper 2 (by decide)
  rw [fixture_joint_empty] at h
  exact Finset.notMem_empty _ h

def fixtureRatMenu (i:ℕ) : Finset ℚ := (latticeFixtureMenu i).image (fun x:ℤ=>(x:ℚ)/537490590)
def fixtureRatRef (i:ℕ) : ℚ := (latticeFixtureLo i:ℚ)/537490590
theorem fixture_denominator_only_allows :
    affineMassPrune latticeFixtureRows fixtureRatMenu fixtureRatRef (226136250/537490590) 2=fixtureRatMenu 2 := by decide +kernel

#print axioms fixture_combined_exclusion
#print axioms fixture_denominator_only_allows
end Erdos287
