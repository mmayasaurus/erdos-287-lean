import SloanBridge
import SloanJoinFrom1694
import SloanJoin0220
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem sloan_joined_through_2760_from_1694 : intervalExcluded 2 (2^14653-1) :=
  intervalExcluded_join 2 (2^11893-1) (2^11893) (2^14653-1)
    sloan_earlier_prefix (sloan_chain_transfer SloanJoin0220) (by decide +kernel)
#print axioms sloan_earlier_prefix
#print axioms sloan_joined_through_2760_from_1694
end Erdos287
