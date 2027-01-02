import SloanBridge
import SloanEarlierJoin0000
import SloanJoin0210
import W1694
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem sloan_earlier_prefix : intervalExcluded 2 (2^11893-1) :=
  intervalExcluded_join 2 w1694U (2^11836) (2^11893-1)
    w1694Complete (sloan_chain_transfer SloanEarlierJoin0000) (by decide +kernel)

theorem sloan_joined_through_2640_from_1694 : intervalExcluded 2 (2^14533-1) :=
  intervalExcluded_join 2 (2^11893-1) (2^11893) (2^14533-1)
    sloan_earlier_prefix (sloan_chain_transfer SloanJoin0210) (by decide +kernel)
#print axioms sloan_earlier_prefix
#print axioms sloan_joined_through_2640_from_1694
end Erdos287
