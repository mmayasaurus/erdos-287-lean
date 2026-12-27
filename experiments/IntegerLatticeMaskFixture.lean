import IntegerEnvelopeFixture
open scoped BigOperators
namespace Erdos287

def fixtureSites (i:ℕ) : Finset ℕ :=
  if i=0 then {39,59,35} else if i=1 then {47,71,3} else {78,91,94}
def fixtureClearedMass (A:Finset ℕ) : ℤ := ∑ j∈A,((537490590/j:ℕ):ℤ)

theorem fixture_menu_actual (i:ℕ) (hi:i∈latticeFixtureRows):
    latticeFixtureMenu i⊆((fixtureSites i).powerset.image fixtureClearedMass) := by
  have h:i=0∨i=1∨i=2:=by simpa [latticeFixtureRows] using hi
  rcases h with rfl|rfl|rfl <;> decide +kernel

theorem fixture_sites_disjoint :
    Disjoint (fixtureSites 0) (fixtureSites 1) ∧
    Disjoint (fixtureSites 0) (fixtureSites 2) ∧
    Disjoint (fixtureSites 1) (fixtureSites 2) := by decide +kernel

theorem fixture_grid_divides (i:ℕ) (hi:i∈latticeFixtureRows) :
    ∀ n∈fixtureSites i,n∣(537490590:ℕ) := by
  have h:i=0∨i=1∨i=2:=by simpa [latticeFixtureRows] using hi
  rcases h with rfl|rfl|rfl <;> decide +kernel

#print axioms fixture_menu_actual
#print axioms fixture_sites_disjoint
#print axioms fixture_grid_divides
end Erdos287
