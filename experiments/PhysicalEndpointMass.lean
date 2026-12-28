import HarmonicMassBracket
import Mathlib.Analysis.Complex.ExponentialBounds
open scoped BigOperators
namespace Erdos287
/-- At every sufficiently large endpoint, a sum-one subset of the
interval has its first denominator no higher than two fifths of
the last. This does not even require the gap rule. -/
theorem sum_one_physical_endpoint (a M:ℕ) (S:Finset ℕ)
    (ha:0<a) (hM:50≤M) (ham:a≤M)
    (hS:S⊆Finset.Icc a M)
    (hs:(∑ d∈S,(d:ℝ)⁻¹)=1):5*a≤2*M := by
  by_contra! hh
  have h20:20≤a:=by omega
  have haR:0<(a:ℝ):=by exact_mod_cast ha
  have hMR:0<(M:ℝ):=by exact_mod_cast ha.trans_le ham
  have hsum:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun d:ℕ=>(d:ℝ)⁻¹) hS (fun d hd _=>by positivity)
  rw [hs] at hsum
  have hharm:=full_interval_log_upper a M ha ham
  have hrat:(M:ℝ)/a≤5/2:=by
    apply (div_le_iff₀ haR).2
    have h:(2:ℝ)*M<5*a:=by exact_mod_cast hh
    linarith
  have hlog:=Real.log_le_log (div_pos hMR haR) hrat
  rw [Real.log_div hMR.ne' haR.ne'] at hlog
  have hlog25:Real.log (5/2:ℝ)<19/20:=by
    rw [show (5/2:ℝ)=2*(5/4) by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    have h2:=Real.log_two_lt_d9
    have h3:=Real.log_le_sub_one_of_pos (show (0:ℝ)<5/4 by norm_num)
    linarith
  have hInv:(a:ℝ)⁻¹≤1/20:=by
    have hh':(20:ℝ)≤a:=by exact_mod_cast h20
    simpa [one_div] using inv_anti₀ (show (0:ℝ)<20 by norm_num) hh'
  linarith
#print axioms sum_one_physical_endpoint
end Erdos287
