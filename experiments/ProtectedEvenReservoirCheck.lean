import EvenReserveExactTarget
open scoped BigOperators
namespace Erdos287

/-- If the target denominator lies off the reserve grid, then no
subselection of that reserve attains exact equality. -/
theorem even_reserve_grid_necessary (a M:ℕ) (H B:Finset ℕ)
    (hB:B⊆safeEvenBaseline (Finset.Icc a M) H ∅ a M)
    (hs:gridMass B=gridMass (Finset.Icc a M\H)-1) :
    (gridMass (Finset.Icc a M\H)-1).den∣(safeEvenBaseline (Finset.Icc a M) H ∅ a M).lcm id := by
  rw [←hs]
  exact grid_mass_den_dvd_lcm _ _ hB

/-- A concrete finite obstruction to using a protected even reserve.
The high omitted sites are separated, and the real target lies between
zero and available mass, yet the reduced rational grid is incompatible. -/
def reserveTestH : Finset ℕ := {9}
def reserveTestA : Finset ℕ := safeEvenBaseline (Finset.Icc 3 10) reserveTestH ∅ 3 10
def reserveTestTarget : ℚ := gridMass (Finset.Icc 3 10\reserveTestH)-1

theorem reserveTest_separated : separatedHoles reserveTestH := by unfold separatedHoles;decide +kernel
theorem reserveTest_good_mass : 0<reserveTestTarget ∧ reserveTestTarget<gridMass reserveTestA := by decide +kernel
theorem reserveTest_grid_fails : ¬reserveTestTarget.den∣reserveTestA.lcm id := by decide +kernel
theorem reserveTest_exclusion (B:Finset ℕ) (hB:B⊆reserveTestA) (hs:gridMass B=reserveTestTarget):False :=
  reserveTest_grid_fails (even_reserve_grid_necessary 3 10 reserveTestH B hB hs)
#print axioms even_reserve_grid_necessary
#print axioms reserveTest_exclusion
end Erdos287
