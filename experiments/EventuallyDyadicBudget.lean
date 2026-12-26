import ActualShortPrimeRows
import Mathlib.Analysis.SpecificLimits.Normed
open Filter
open scoped Topology
namespace Erdos287

/-- A fixed polynomial and fixed multiplier are eventually dominated
    by a dyadic exponential. -/
theorem eventually_poly_le_dyadic (C:ℝ) (d:ℕ) (hC:0≤C) :
    ∀ᶠ k:ℕ in atTop,C*((k:ℝ)+1)^d≤(2:ℝ)^k := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ)<2)).comp
    (tendsto_add_atTop_nat 1)
  have h := ht.eventually (eventually_lt_nhds (show (0:ℝ)<1/(2*C+1) by positivity))
  filter_upwards [h] with k hk
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ] at hk
  have hp : (0:ℝ)<(2:ℝ)^k := by positivity
  have hh := (div_lt_iff₀ (show (0:ℝ)<(2:ℝ)^k*2 by positivity)).mp hk
  have hh' := (lt_div_iff₀ (show (0:ℝ)<2*C+1 by positivity)).mp (show ((k:ℝ)+1)^d < ((2:ℝ)^k*2)/(2*C+1) by
    convert hh using 1 <;> ring)
  nlinarith [pow_nonneg (show 0≤(k:ℝ)+1 by positivity) d]

/-- The dyadic choice eliminates the short-row contribution at any
    desired fixed sparsity factor. -/
theorem dyadic_short_tolerance (M B k Q:ℕ)
    (hQ:0<Q) (hk:1≤k) (hB:(48*Q+2)*k≤B) (hkB:k≤B) :
    (Q:ℝ)*((k+1:ℝ)*12*M/(B-k+1:ℕ))≤M := by
  have h1 : 12*Q*(k+1)≤B-k+1 := by
    have hh : 12*Q≤12*Q*k := by
      simpa using Nat.mul_le_mul_left (12*Q) hk
    nlinarith [Nat.sub_add_cancel hkB]
  have h1' : 12*(Q:ℝ)*((k:ℝ)+1)≤((B-k+1:ℕ):ℝ) := by exact_mod_cast h1
  have hpos : (0:ℝ)<((B-k+1:ℕ):ℝ) := by positivity
  have he : (Q:ℝ)*((k+1:ℝ)*12*M/(B-k+1:ℕ))=(Q:ℝ)*((k:ℝ)+1)*12*M/(B-k+1:ℕ) := by ring
  rw [he]
  apply (div_le_iff₀ hpos).2
  have hh := mul_le_mul_of_nonneg_right h1' (show 0≤(M:ℝ) by positivity)
  nlinarith

#print axioms eventually_poly_le_dyadic
#print axioms dyadic_short_tolerance
end Erdos287
