import CompactPrimeGridContact
namespace Erdos287.CompactPole
set_option maxHeartbeats 200000
theorem rb_interval_grid_obstruction (S:Finset ℕ)
    (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600) :
    ¬(gridMass S).den∣4324320 := by
  refine prime_grid_contact S 350 1600 1093 547 1 2 4324320 1093
    (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_ hg
    (by decide) (by decide) dvd_rfl (by decide)
  intro d hd
  have h:=Finset.mem_Icc.mp (hS hd)
  omega
#print axioms rb_interval_grid_obstruction
end Erdos287.CompactPole
