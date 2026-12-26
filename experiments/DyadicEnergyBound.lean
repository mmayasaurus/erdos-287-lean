import EventualScaleSelection
import Mathlib.Analysis.Complex.ExponentialBounds
namespace Erdos287
/-- An exact logarithm is bounded uniformly by the dyadic exponent,
    so the energy budget can use an integer. -/
theorem log_energy_le_dyadic (p M B t k:ℕ)
    (hp:0<p) (hpM:p≤M) (hM:M<2^(B+1)) (hB:B<t*(k+1)) :
    Real.log (2*(p:ℝ))≤((t*(k+1)+2:ℕ):ℝ) := by
  have h1 : 2*p≤2^(B+2) := by
    rw [show B+2=B+1+1 by omega,pow_succ]
    nlinarith
  have h1' : (2:ℝ)*p≤(2:ℝ)^(B+2) := by exact_mod_cast h1
  have hl := Real.log_le_log (by positivity : 0<(2:ℝ)*p) h1'
  rw [Real.log_pow] at hl
  have hlog : Real.log 2≤1 := by linarith [Real.log_two_lt_d9]
  have hB' : (B:ℝ)+2≤((t*(k+1)+2:ℕ):ℝ) := by exact_mod_cast (by omega : B+2≤t*(k+1)+2)
  have hh := mul_le_mul_of_nonneg_left hlog (show 0≤((B+2:ℕ):ℝ) by positivity)
  push_cast at hh hl
  linarith
#print axioms log_energy_le_dyadic
end Erdos287
