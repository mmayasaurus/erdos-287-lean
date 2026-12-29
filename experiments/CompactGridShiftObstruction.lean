import CompactIntervalGridObstruction
namespace Erdos287.CompactPole
theorem interval_grid_shift_obstruction (S:Finset ℕ)
    (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600)
    (q:ℚ) (hq:q.den∣4324320) : gridMass S≠q := by
  intro he
  exact rb_interval_grid_obstruction S hS hg (he.symm ▸ hq)
#print axioms interval_grid_shift_obstruction
end Erdos287.CompactPole
