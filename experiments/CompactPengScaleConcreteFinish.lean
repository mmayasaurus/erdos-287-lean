import CompactPengScaleConcrete
import Mathlib.Tactic
namespace Erdos287.CompactPole
/-- All fixed logarithmic costs in Eq. (19) obey the reduced
scale inequality once the pre-sieve's elementary product bound
is supplied. The spectral constant is the one in Peng's Lean code. -/
theorem compact_peng_concrete_scale (k:ℕ) (D W x:ℝ) (hk:10^4≤k)
    (hD:0<D) (hW:0<W) (hDb:D≤(2:ℝ)^(k^10))
    (hWb:W≤D*(4:ℝ)^(2^(2*k^6):ℕ))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    (2:ℝ)^(k^8+4)*
        (Real.log ((10:ℝ)^100*D*W*k)+Real.log ((2:ℝ)^((2:ℝ)^(10^24:ℕ)))+
          Real.log (2+Real.log x))≤(Real.log x)^(1/1000:ℝ) := by
  exact compact_peng_scale_from_M k _ _ x (by omega)
    (compact_peng_presieve_log k D W (by omega) hD hW hDb hWb)
    (compact_peng_spectral_log k hk) hx

/-- The improved threshold still dominates the original 26-group
threshold whenever the new dimension is no smaller. -/
theorem compact_peng_threshold_mono (k l:ℕ) (hkl:k≤l) :
    (2:ℝ)^(2^(1024*k^8):ℕ)≤(2:ℝ)^(2^(1024*l^8):ℕ) := by
  apply pow_le_pow_right₀ (by norm_num)
  apply Nat.pow_le_pow_right (by norm_num)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkl _)

#print axioms compact_peng_concrete_scale
#print axioms compact_peng_threshold_mono
end Erdos287.CompactPole
