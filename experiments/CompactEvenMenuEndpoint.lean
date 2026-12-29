import CompactEvenMenuRepair
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def evenEndpoint : ℕ := 10*13^115+1
def evenExponents (p:ℕ) : ℕ := if p=13 then 115 else if p=17 then 104 else if p=19 then 100 else 94
theorem large_even_endpoint :
    ∃ S⊆Finset.Icc 2 evenEndpoint,compactGapSafe S 2 evenEndpoint ∧
      ∀ p∈evenBasePrimes,(p:ℤ)^(evenExponents p)∣∑ d∈S,((evenD evenEndpoint/d:ℕ):ℤ) := by
  apply even_fixed_prime_exists evenEndpoint evenExponents (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
#print axioms large_even_endpoint
end Erdos287.FreeLayerLift
