import CompactPengAugmentedHighFrequency
import Mathlib.Tactic
open MeasureTheory Set Filter
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

/-- Absolute normalization for the retained n-dimensional pole model:
the scalar is a reciprocal Mertens product, n factors of a frozen
prime product of norm at most one, and v^n. -/
theorem compact_small_joint_scalar_bound (k n:ℕ) (hn:n≤k) (v P:ℝ) (F:ℂ)
    (hv:1≤v) (hP:0<P) (hPinv:P⁻¹≤(2+v)^4) (hF:‖F‖≤1) :
    ‖((P:ℂ)⁻¹*F^n*((v:ℂ)^n))‖≤(2+v)^4*v^k := by
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hP,
    norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤v)]
  have he:‖F‖^n≤1:=pow_le_one₀ (norm_nonneg _) hF
  have hvn:v^n≤v^k:=pow_le_pow_right₀ hv hn
  calc
    _≤(2+v)^4*1*v^k:=by gcongr
    _=_:=by ring

/-- The scalar, kernel and capped Euler product bounds imply the
pointwise high-frequency majorant. No Euler estimate is assumed
implicitly; it is the final hypothesis. -/
theorem compact_normalized_euler_bound (k n:ℕ) (hn:n≤k) (v P:ℝ) (F K A:ℂ)
    (hv:1≤v) (hP:0<P) (hPinv:P⁻¹≤(2+v)^4) (hF:‖F‖≤1)
    (hA:‖A‖≤(1+v)^(12*k)) :
    ‖((P:ℂ)⁻¹*F^n*((v:ℂ)^n))*K*A‖≤
      (v^k*(1+v)^(12*k)*(2+v)^4)*‖K‖ := by
  rw [norm_mul,norm_mul]
  have hs:=compact_small_joint_scalar_bound k n hn v P F hv hP hPinv hF
  calc
    _≤((2+v)^4*v^k)*‖K‖*(1+v)^(12*k):=by gcongr
    _=_:=by ring

#print axioms compact_small_joint_scalar_bound
#print axioms compact_normalized_euler_bound
end
end Erdos287.CompactPole
