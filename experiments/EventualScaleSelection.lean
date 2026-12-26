import ScalePowerBudget
open Filter
open scoped Topology
namespace Erdos287

/-- Fixed dyadic growth eventually meets the divisor constant and
    all numerical Fourier thresholds, with explicit integer k. -/
theorem eventually_scale_constants (t Q:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,
      3*(48*t+1)^(48*t*2^(48*t))*2^(2*t)≤2^(2*t*k) ∧
      ((t*(k+1)+2:ℕ):ℝ)^12≤(2:ℝ)^k ∧
      (2*(Q:ℝ))^12≤((2:ℝ)^k)^11 ∧
      (28*(Q:ℝ))^12≤((2:ℝ)^k)^11 ∧
      (128*(Q:ℝ)^3)^4≤((2:ℝ)^k)^3 := by
  let C : ℕ := 3*(48*t+1)^(48*t*2^(48*t))*2^(2*t)
  have htend : Tendsto (fun k:ℕ=>(2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have he := htend.eventually_ge_atTop (C:ℝ)
  have h1 := htend.eventually_ge_atTop ((2*(Q:ℝ))^12)
  have h2 := htend.eventually_ge_atTop ((28*(Q:ℝ))^12)
  have h3 := htend.eventually_ge_atTop ((128*(Q:ℝ)^3)^4)
  have hpoly := eventually_poly_le_dyadic (((t+2:ℕ):ℝ)^12) 12 (by positivity)
  filter_upwards [he,h1,h2,h3,hpoly] with k he h1 h2 h3 hpoly
  have hX : (1:ℝ)≤(2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hX' (n:ℕ) (hn:1≤n) : (2:ℝ)^k≤((2:ℝ)^k)^n := by
    conv_lhs => rw [←pow_one ((2:ℝ)^k)]
    exact pow_le_pow_right₀ hX hn
  refine ⟨?_,?_,h1.trans (hX' 11 (by decide)),h2.trans (hX' 11 (by decide)),h3.trans (hX' 3 (by decide))⟩
  · have hh : C≤2^k := by exact_mod_cast he
    exact hh.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  · have h : ((t*(k+1)+2:ℕ):ℝ)≤((t+2:ℕ):ℝ)*((k:ℝ)+1) := by
      push_cast
      nlinarith
    calc
      _≤(((t+2:ℕ):ℝ)*((k:ℝ)+1))^12 := pow_le_pow_left₀ (by positivity) h _
      _=((t+2:ℕ):ℝ)^12*((k:ℝ)+1)^12 := by rw [mul_pow]
      _≤_ := hpoly

#print axioms eventually_scale_constants
end Erdos287
