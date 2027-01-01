import XingProtectedWeightedFrequency

import XingDyadicLogBudget
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The joined frequency range also has a negligible total cosine product.
The remaining near-zero band is not included. -/
theorem xing_protected_weighted_sum (k d:ℕ) (hk:64≤k) :
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→∀ B:Finset ℕ,∀ F:Finset ℤ,∀ u:ℕ→ℝ,
      B.card≤2^(5*h/2) → F.card≤xingOddLCM (2^y) →
      (∀ n:ℕ,1/4≤u n ∧ u n≤3/4) →
      (∀ f∈F,(2:ℤ)^(7*h/4)≤f ∧
        2*f≤(xingOddLCM (2^y):ℤ)) →
      (∑ f∈F,‖∏ n∈((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣xingOddLCM (2^y)∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B,
          ((1-(u n:ℂ))+(u n:ℂ)*Complex.exp
          (2*(Real.pi:ℂ)*((((xingDist f n).toNat:ℝ)/n:ℝ):ℂ)*Complex.I))‖)≤
        Real.exp (-((2:ℝ)^(h/3))/16) := by
  filter_upwards [xing_protected_weighted_frequency k d hk,eventually_ge_atTop (256:ℕ)] with h hh h32
  obtain ⟨y,hy,hd⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B F u hB hF hu hf
  let Q:=xingOddLCM (2^y)
  have hQ:(0:ℝ)<Q:=by exact_mod_cast xing_odd_lcm_pos (2^y)
  have hlog:=xing_dyadic_log_budget h y (by omega) hy
  change Real.log (Q:ℝ)≤(2:ℝ)^(h/4) at hlog
  have he:(2:ℝ)^(h/4)*16≤(2:ℝ)^(h/3):=by
    calc
      _=(2:ℝ)^(h/4+4):=by rw [pow_add];norm_num
      _≤_:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega)
  have hFR:(F.card:ℝ)≤Q:=by exact_mod_cast hF
  calc
    _≤∑ _f∈F,Real.exp (-((2:ℝ)^(h/3))/8):=
      Finset.sum_le_sum fun f hm=>hd J hJ hJb hJL B f u hB (hf f hm).1 (hf f hm).2 hu
    _=(F.card:ℝ)*Real.exp (-((2:ℝ)^(h/3))/8):=by simp
    _≤(Q:ℝ)*Real.exp (-((2:ℝ)^(h/3))/8):=mul_le_mul_of_nonneg_right hFR (Real.exp_nonneg _)
    _=Real.exp (Real.log (Q:ℝ)-((2:ℝ)^(h/3))/8):=by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hQ,neg_div]
    _≤_:=Real.exp_le_exp.mpr (by linarith)

#print axioms xing_protected_weighted_sum
end Erdos287
