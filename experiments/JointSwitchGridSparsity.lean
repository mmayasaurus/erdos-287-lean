import JointSwitchFixture
namespace JointSwitchFixture
def reachableMass : Finset ℕ := (Finset.univ : Finset (Fin 128)).image switchMass

/-- The natural integer grid is too optimistic on the actual fixture:
each displacement is on a grid of step 190, but not even two
consecutive grid points are present. -/
theorem grid_step_dvd : ∀ m : Fin 128, 190 ∣ switchMass m - base := by decide +kernel

theorem no_neighbor_grid_mass : ∀ m : Fin 128, switchMass m+190 ∉ reachableMass := by decide +kernel

theorem exactly_128_masses : reachableMass.card=128 := by decide +kernel

#print axioms grid_step_dvd
#print axioms no_neighbor_grid_mass
#print axioms exactly_128_masses
end JointSwitchFixture
