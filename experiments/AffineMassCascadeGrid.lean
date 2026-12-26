import AffineMassCascade
open scoped BigOperators
namespace Erdos287

theorem cascade_grid_before :
    (massCascadeRows.erase 1).lcm (fun j=>massDifferenceGrid (massCascadeMenu j) (massCascadeRef j))=52387776 := by decide +kernel
theorem cascade_grid_after :
    (massCascadeRows.erase 1).lcm (fun j=>massDifferenceGrid
      (affineMassStep massCascadeRows massCascadeRef massCascadeTarget massCascadeMenu 0 j) (massCascadeRef j))=272853 := by decide +kernel

theorem cascade_first_mass_grid_one :
    massDifferenceGrid
      (affineMassStep massCascadeRows massCascadeRef massCascadeTarget massCascadeMenu 0 0)
      (massCascadeRef 0) = 1 := by decide +kernel
#print axioms cascade_grid_before
#print axioms cascade_grid_after
#print axioms cascade_first_mass_grid_one
end Erdos287
