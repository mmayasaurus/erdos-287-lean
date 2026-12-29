import MixedPacketBridgeFixture
import FineGridPairBarrier
namespace Erdos287
open scoped BigOperators

/-- The bridge starts below the universal single-positive-pair
floor and extends past it without any missing correction indices. -/
theorem mixed_bridge_crosses_pair_floor :
    (1:ℚ)/21621600 < 1/(730:ℚ)^2 ∧ (1:ℚ)/(730:ℚ)^2 < 63350/21621600 := by norm_num

/-- Every denomination-pair increment individually fails to reach
the first microscopic step, whereas the packet grid provides it. -/
theorem mixed_bridge_smaller_than_pair (x y:ℕ) (hx:0 < x) (hxy:x < y) (hy:y ≤ 730) :
    (1:ℚ)/21621600 < 1/(x:ℚ)-1/(y:ℚ) :=
  mixed_bridge_crosses_pair_floor.1.trans_le (reciprocal_switch_floor x y 730 hx hxy hy)

#print axioms mixed_bridge_smaller_than_pair
end Erdos287
