import XingCombinedFrequencyEnergyLarge
import XingPhaseCosineEnergy
import XingDyadicLogBudget
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- The joined frequency range also has a negligible total cosine product.
The remaining near-zero band is not included. -/
theorem xing_combined_frequency_sum_large (k:ℕ) (hk:64≤k) :
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ B:Finset ℕ,∀ F:Finset ℤ,
      B.card≤2^(5*h/2) → F.card≤xingOddLCM (2^y) →
      (∀ f∈F,(2:ℤ)^(7*h/4)≤f ∧
        2*f≤(xingOddLCM (2^y):ℤ)) →
      (∑ f∈F,∏ n∈((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣xingOddLCM (2^y))\B,
          |Real.cos (Real.pi*((xingDist f n).toNat:ℝ)/n)|)≤
        Real.exp (-((2:ℝ)^(h/3))/4) := by
  filter_upwards [xing_combined_frequency_energy_large k hk,eventually_ge_atTop (64:ℕ)] with h hh h32
  obtain ⟨y,hy,hd⟩:=hh
  refine ⟨y,hy,?_⟩
  intro B F hB hF hf
  let Q:=xingOddLCM (2^y)
  have hQ:(0:ℝ)<Q:=by exact_mod_cast xing_odd_lcm_pos (2^y)
  have hlog:=xing_dyadic_log_budget h y (by omega) hy
  change Real.log (Q:ℝ)≤(2:ℝ)^(h/4) at hlog
  have he:(2:ℝ)^(h/4)*4≤(2:ℝ)^(h/3):=by
    calc
      _=(2:ℝ)^(h/4+2):=by rw [pow_add];norm_num
      _≤_:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega)
  have hFR:(F.card:ℝ)≤Q:=by exact_mod_cast hF
  calc
    _≤∑ _f∈F,Real.exp (-((2:ℝ)^(h/3))/2):=
      by
        apply Finset.sum_le_sum
        intro f hm
        have hh:=xing_energy_cosine_bound _ f ((2:ℚ)^(h/3))
          (fun n hn=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2.1)
          (hd B f hB (hf f hm).1 (hf f hm).2)
        push_cast at hh
        exact hh
    _=(F.card:ℝ)*Real.exp (-((2:ℝ)^(h/3))/2):=by simp
    _≤(Q:ℝ)*Real.exp (-((2:ℝ)^(h/3))/2):=mul_le_mul_of_nonneg_right hFR (Real.exp_nonneg _)
    _=Real.exp (Real.log (Q:ℝ)-((2:ℝ)^(h/3))/2):=by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hQ,neg_div]
    _≤_:=Real.exp_le_exp.mpr (by linarith)

#print axioms xing_combined_frequency_sum_large
end Erdos287
