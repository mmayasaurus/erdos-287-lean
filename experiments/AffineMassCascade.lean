import AffineMassSweep
open scoped BigOperators
namespace Erdos287
def massCascadeRows : Finset ℕ := {0,1,2}
def massCascadeMenu (i:ℕ) : Finset ℚ :=
  if i=0 then {1/57,121/3648,2305/32832}
  else if i=1 then {1/66,34/1155,401/5775}
  else {134/4473,132/4331,1/63}
def massCascadeRef (i:ℕ) : ℚ :=
  if i=0 then 121/3648 else if i=1 then 1/66 else 1/63
def massCascadeTarget : ℚ := 114287/842688

theorem massCascade_individual (i:ℕ) (hi:i∈massCascadeRows) :
    (affineMassPrune massCascadeRows massCascadeMenu massCascadeRef massCascadeTarget i).Nonempty := by
  have h:i=0∨i=1∨i=2:=by simpa [massCascadeRows] using hi
  rcases h with rfl|rfl|rfl <;> decide +kernel
theorem massCascade_first :
    affineMassPrune massCascadeRows massCascadeMenu massCascadeRef massCascadeTarget 0 = {121/3648} := by decide +kernel
theorem massCascade_second_empty :
    affineMassSweep massCascadeRows massCascadeRef massCascadeTarget massCascadeMenu [0,1] 1=∅ := by decide +kernel
theorem massCascade_exclusion (x:ℕ→ℚ) (hx:∀ j∈massCascadeRows,x j∈massCascadeMenu j)
    (hs:∑ j∈massCascadeRows,x j=massCascadeTarget):False :=
  affine_mass_sweep_exclusion _ _ _ _ _ hx hs [0,1] 1 (by decide) massCascade_second_empty
#print axioms massCascade_individual
#print axioms massCascade_exclusion
end Erdos287
