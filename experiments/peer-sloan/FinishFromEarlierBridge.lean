import SloanJoinFrom1694
import SloanFractional
import PeerHighWindow12
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
/-- The earlier 57-row bridge supplies the initial range.
Only the final independently replayed suffix chain is required. -/
theorem sloan_full_prefix_from_earlier_bridge
    (h : Windows.Chain (2^11893) (2^16970-1)) :
    intervalExcluded 2 (1053741*2^16970/1000000) :=
  intervalExcluded_join 2 (2^11893-1) (2^11893) _
    sloan_earlier_prefix (sloan_chain_transfer (Windows.Chain.join (2^16970-1) h (by
      have hpos:1≤(2^16970:ℕ):=by decide +kernel
      rw [Nat.sub_add_cancel hpos]
      exact SloanFractional))) (by decide +kernel)

theorem high12_full_prefix_from_chain
    (h : Windows.Chain (2^11893) (2^16970-1)) :
    intervalExcluded 2 peerHigh12U :=
  peerHigh12Joined (sloan_full_prefix_from_earlier_bridge h)
#print axioms sloan_full_prefix_from_earlier_bridge
#print axioms high12_full_prefix_from_chain
end Erdos287
