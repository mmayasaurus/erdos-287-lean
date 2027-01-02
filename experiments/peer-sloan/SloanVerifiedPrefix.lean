import SloanBridge
import SloanSuffix0000
import SloanSuffix0012
import SloanOverlap
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000
theorem sloan_twentyfour_interval : intervalExcluded (2^11893) (2^11917-1) :=
  sloan_chain_transfer (Windows.Chain.join (2^11905-1) SloanSuffix0000
    (by have he:1≤(2^11905:ℕ):=by decide +kernel; rw [Nat.sub_add_cancel he]; exact SloanSuffix0012))
#print axioms sloan_twentyfour_interval
end Erdos287
