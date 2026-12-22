module
public import RequestBitsetIff
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000
theorem early42967_missing28330 :
    (requestBits 42967 26771144400 [] (List.range' 1 24)).testBit 28330 = false := by decide +kernel
theorem early42967_saturates25 :
    bitReach 42967 ((List.range' 1 25).map (fun k => 26771144400/k)) = 2^42967-1 := by decide +kernel
theorem row108877_omit11 :
    ∀ ks ∈ choices (List.range' 1 24),
    108877 ∣ (ks.map (fun k => 5354228880/k)).sum → 11 ∉ ks := by
  intro ks hm he h11
  apply forbidden_request_bits 108877 5354228880 (by decide) [11] (List.range' 1 24)
    (by decide +kernel) (by decide +kernel) ks hm he
  intro r hr _
  have eq : r = 11 := by simpa using hr
  simpa [eq] using h11
#print axioms row108877_omit11
end Erdos287
