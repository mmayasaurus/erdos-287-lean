import ProtectedPacketFixture
import FineGridPairBarrier
namespace Erdos287
/-- The first packet step is strictly smaller than every nonzero
positive pair increment in the entire denominator interval. -/
theorem microscopic_packet_step :
    (1:ℚ)/14414400 < 1/(730:ℚ)^2 := by norm_num

theorem single_switch_cannot_match_packet (x y:ℕ) (hx:0 < x) (hxy:x < y) (hy:y ≤ 730) :
    (1:ℚ)/x-1/y≠1/14414400 := by
  intro h
  have hbound:=reciprocal_switch_floor x y 730 hx hxy hy
  rw [h] at hbound
  exact (not_le_of_gt microscopic_packet_step) hbound

#print axioms single_switch_cannot_match_packet
end Erdos287
