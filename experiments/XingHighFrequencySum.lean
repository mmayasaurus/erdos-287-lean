import XingDyadicCosineDecay
import XingDyadicLogBudget
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- Even summing over the full modulus cannot defeat the high-frequency
decay on the dyadic benchmark. The low-frequency endpoint bands are not
included in the estimate. -/
theorem xing_high_frequency_sum (k:ℕ) (hk:64≤k) :
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ B:Finset ℕ,∀ F:Finset ℤ,
      B.card≤2^(2*h) → F.card≤xingOddLCM (2^y) →
      (∀ f∈F,(2:ℤ)^(2*h)<2*f ∧
        2*f+(2:ℤ)^(2*h)<2*(xingOddLCM (2^y):ℤ)) →
      (∑ f∈F,∏ n∈((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣xingOddLCM (2^y))\B,
          |Real.cos (Real.pi*((xingDist f n).toNat:ℝ)/n)|)≤
        Real.exp (-((2:ℝ)^(h/2))/4) := by
  filter_upwards [xing_dyadic_cosine_decay k hk,eventually_ge_atTop (32:ℕ)] with h hh h32
  obtain ⟨y,hy,hd⟩:=hh
  refine ⟨y,hy,?_⟩
  intro B F hB hF hf
  let Q:=xingOddLCM (2^y)
  have hQ:(0:ℝ)<Q:=by exact_mod_cast xing_odd_lcm_pos (2^y)
  have hlog:=xing_dyadic_log_budget h y h32 hy
  change Real.log (Q:ℝ)≤(2:ℝ)^(h/4) at hlog
  have he:(2:ℝ)^(h/4)*4≤(2:ℝ)^(h/2):=by
    calc
      _=(2:ℝ)^(h/4+2):=by rw [pow_add];norm_num
      _≤_:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega)
  have hFR:(F.card:ℝ)≤Q:=by exact_mod_cast hF
  calc
    _≤∑ _f∈F,Real.exp (-((2:ℝ)^(h/2))/2):=
      Finset.sum_le_sum fun f hm=>hd B f hB (hf f hm).1 (hf f hm).2
    _=(F.card:ℝ)*Real.exp (-((2:ℝ)^(h/2))/2):=by simp
    _≤(Q:ℝ)*Real.exp (-((2:ℝ)^(h/2))/2):=mul_le_mul_of_nonneg_right hFR (Real.exp_nonneg _)
    _=Real.exp (Real.log (Q:ℝ)-((2:ℝ)^(h/2))/2):=by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hQ];ring
    _≤_:=Real.exp_le_exp.mpr (by linarith)

#print axioms xing_high_frequency_sum
end Erdos287
