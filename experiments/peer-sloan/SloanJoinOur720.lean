import SloanBridge
import SloanJoin0050
import W1778
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000
theorem sloan_joined_through_720 : intervalExcluded 2 (2^12613-1) :=
  intervalExcluded_join 2 w1778U (2^11893) (2^12613-1)
    w1778Complete (sloan_chain_transfer SloanJoin0050) (by decide +kernel)
#print axioms sloan_joined_through_720
end Erdos287
