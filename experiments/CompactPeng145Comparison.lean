import CompactPeng145TightenedDimension
namespace Erdos287.CompactPole
/-- Pure symbolic comparison of the two *candidate* upper-scale
parameters. Does not assert the smaller upper-tail theorem itself. -/
theorem compact_145_dominant_exponent_ratio (k l:ℕ)
    (hk:0<k) (hkl:2^9*k≤l) :
    2^80*(1024*k^8)≤262144*l^8 := by
  have hh:((2:ℕ)^9*k)^8≤l^8:=Nat.pow_le_pow_left hkl 8
  rw [mul_pow,←pow_mul] at hh
  have hmul:=Nat.mul_le_mul_left 262144 hh
  norm_num at hmul ⊢
  omega

theorem compact_145_dimension_compare (E F:ℕ)
    (h: E+9≤F) :
    2^9*(145*2^E)≤145*2^F := by
  calc
    _ = 145*2^(E+9):=by rw [pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)
#print axioms compact_145_dominant_exponent_ratio
#print axioms compact_145_dimension_compare
end Erdos287.CompactPole
