import SloanBridge
import SloanJoin0160
import W1778
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000
theorem sloan_joined_through_2040 : intervalExcluded 2 (2^13933-1) :=
  intervalExcluded_join 2 w1778U (2^11893) (2^13933-1)
    w1778Complete (sloan_chain_transfer SloanJoin0160) (by decide +kernel)
#print axioms sloan_joined_through_2040
end Erdos287
