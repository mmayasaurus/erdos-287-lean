import SloanBridge
import SloanSuffix0000
import SloanSuffix0012
import SloanSuffix0024
import SloanVerifiedPrefix
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000
theorem sloan_thirtysix_interval : intervalExcluded (2^11893) (2^11929-1) := by
  apply intervalExcluded_join _ (2^11917-1) (2^11917) _
    sloan_twentyfour_interval (sloan_chain_transfer SloanSuffix0024)
  have he:1≤(2^11917:ℕ):=by decide +kernel
  rw [Nat.sub_add_cancel he]
#print axioms sloan_thirtysix_interval
end Erdos287
