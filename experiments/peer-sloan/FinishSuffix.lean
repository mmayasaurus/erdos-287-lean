import SloanBridge
import SloanFractional
import WandyJoin
import W1778
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
/-- Final transfer once every independent certificate block has replayed.
The chain parameter cannot be omitted until those checks are complete. -/
theorem sloan_full_prefix_from_chain (h : Windows.Chain (2^11893) (2^16970-1)) :
    intervalExcluded 2 (1053741*2^16970/1000000) :=
  intervalExcluded_join 2 w1778U (2^11893) _
    w1778Complete (sloan_chain_transfer (Windows.Chain.join (2^16970-1) h (by
      have hpos:1≤(2^16970:ℕ):=by decide +kernel
      rw [Nat.sub_add_cancel hpos]
      exact SloanFractional))) (by decide +kernel)
theorem wandy_full_prefix_from_chain (h : Windows.Chain (2^11893) (2^16970-1)) :
    intervalExcluded 2 (5^24*2^16945) :=
  wandy_joined_from_sloan (sloan_full_prefix_from_chain h)
#print axioms sloan_full_prefix_from_chain
#print axioms wandy_full_prefix_from_chain
end Erdos287
