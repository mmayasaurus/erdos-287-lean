import XingUniformProductSupply
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- If the upper product band lies below a root-sized fraction of the
target and the lower band lies above the target divided by the next
prime factor, the cofactor window has enough space. This version uses
only integer inequalities, suitable for variable exponent r. -/
theorem xing_root_band_geometry (X Z L U r K C:ℕ)
    (hC:0<C) (hX:0<X) (hwidth:Z≤C*(Z-X))
    (hlo:Z<L^r*L)
    (hhi: C*(U^r*(2*(K+L.sqrt+2)*60+4))≤Z) :
    Z<L^r*L ∧ U^r*(2*(K+L.sqrt+2)*60+4)≤Z-X := by
  exact ⟨hlo,Nat.le_of_mul_le_mul_left (hhi.trans hwidth) hC⟩

/-- The dyadic prime band can be broad, so long as its factor 2^r
is smaller than the remaining cofactor headroom. -/
theorem xing_dyadic_band_geometry (Z L r K C:ℕ)
    (hlo:Z<L^(r+1))
    (hhi:C*(2^r*L^r*(2*(K+L.sqrt+2)*60+4))≤Z) :
    Z<L^r*L ∧ C*((2*L)^r*(2*(K+L.sqrt+2)*60+4))≤Z := by
  rw [pow_succ] at hlo
  rw [mul_pow]
  exact ⟨hlo,hhi⟩

#print axioms xing_root_band_geometry
#print axioms xing_dyadic_band_geometry
end Erdos287
