import CompactPengShortRootPaid
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000

/-- Short-root discrepancy can be summed with any signed coefficients of
total absolute mass at most N^(1/250), giving the existing rounding budget.
This does not claim the long-root factorable sieve estimate. -/
theorem compact_weighted_short_root_error (Q:Finset ℕ) (c S M:ℕ→ℝ) (N:ℝ)
    (hN:1≤N) (herr:∀ q∈Q,|S q-M q|≤N^(976/1000:ℝ))
    (hc:∑ q∈Q,|c q|≤N^(1/250:ℝ)):
    |(∑ q∈Q,c q*S q)-(∑ q∈Q,c q*M q)|≤N^(98/100:ℝ):=by
  rw [←sum_sub_distrib]
  simp_rw [←mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  simp_rw [abs_mul]
  calc
    _≤∑ q∈Q,|c q| *N^(976/1000:ℝ):=sum_le_sum (fun q hq=>mul_le_mul_of_nonneg_left (herr q hq) (abs_nonneg _))
    _=(∑ q∈Q,|c q|)*N^(976/1000:ℝ):=by rw [sum_mul]
    _≤N^(1/250:ℝ)*N^(976/1000:ℝ):=mul_le_mul_of_nonneg_right hc (by positivity)
    _=_:=by rw [←rpow_add (by linarith:0<N)];norm_num
#print axioms compact_weighted_short_root_error
end
end Erdos287.CompactPole
