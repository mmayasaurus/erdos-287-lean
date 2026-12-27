import ContactDebtGridLower171
open scoped BigOperators
namespace Erdos287
theorem debt171_rounded_core_upper (S:Finset ℕ) (hS:S⊆Finset.Icc 26 171)
    (hg:gapSafe S 26 171) (hs:gridMass S=1):
    gridMass (debt171Core S)≤2345/2520 := by
  have h:=debt171_grid_lower S hS hg hs
  have hsum:=(debt171_partition_mass S hS).trans hs
  linarith
#print axioms debt171_rounded_core_upper
end Erdos287
