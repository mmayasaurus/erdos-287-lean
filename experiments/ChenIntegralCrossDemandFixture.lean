import ChenIntegralCrossFixture
import ChenDemandResidualUpper
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Neither parity row contains consecutive integers. The exact
sum-one choices are locally valid, but the even-row omissions
force an odd-row demand that the unique complementary fiber misses. -/
theorem chen_integral_fixture_cross_failure :
    rowGapSafe chenIntegralU {4,6,10,12} ∧
    rowGapSafe chenIntegralV {3,15} ∧
    7∈crossDemand chenIntegralU chenIntegralV {4,6,10,12} ∧
    7∉({3,15}:Finset ℕ) ∧
    (∑ n∈({4,6,10,12}:Finset ℕ),chenIntegralW n)+
      (∑ n∈({3,15}:Finset ℕ),chenIntegralW n)=1 := by
  decide +kernel

theorem chen_integral_fixture_demand_overmass :
    (∑ n∈({4,6,10,12}:Finset ℕ),chenIntegralW n)+
      (∑ n∈crossEndpointDemand chenIntegralU chenIntegralV {4,6,10,12} 3 15,chenIntegralW n)>1 := by
  decide +kernel

#print axioms chen_integral_fixture_cross_failure
#print axioms chen_integral_fixture_demand_overmass
end
end Erdos287
