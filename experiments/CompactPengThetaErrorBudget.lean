import CompactPengConcreteThetaInput
namespace Erdos287.CompactPole
noncomputable section
/-- Peng's stated progression estimate consists of the character estimate
and a prime-power error. This pays both in the compact count budget.
No zero-free-region claim is made here. -/
theorem compact_theta_error_budget (T:ℝ) (hT:1≤T) :
    (1000000000000:ℝ)*T^(31/32:ℝ)*(1+Real.log T)^2+
       2*Real.sqrt T*Real.log T ≤ compactThetaError T :=by
  have hlog:0≤Real.log T:=Real.log_nonneg hT
  have hs:Real.sqrt T≤T^(31/32:ℝ):=by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hP:0≤T^(31/32:ℝ):=Real.rpow_nonneg (by linarith) _
  have h1:2*Real.log T≤(1+Real.log T)^2:=by nlinarith [sq_nonneg (Real.log T)]
  have h2:2*Real.sqrt T*Real.log T≤T^(31/32:ℝ)*(1+Real.log T)^2:=by
    calc
      _≤2*T^(31/32:ℝ)*Real.log T:=by gcongr
      _=T^(31/32:ℝ)*(2*Real.log T):=by ring
      _≤_:=mul_le_mul_of_nonneg_left h1 hP
  unfold compactThetaError
  nlinarith [mul_nonneg hP (sq_nonneg (1+Real.log T))]
#print axioms compact_theta_error_budget
end
end Erdos287.CompactPole
