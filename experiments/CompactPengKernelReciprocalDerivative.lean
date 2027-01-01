import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic
open scoped Nat
namespace Erdos287.CompactPole

/-- Derivatives of the denominator factor on the support of the
extended primitive (t/h > -1/2). -/
theorem kernel_reciprocal_derivative (j:ℕ) (h t:ℝ) (hh:0<h)
    (ht:-h/2<t) :
    |iteratedDeriv j (fun t:ℝ=>1/(1+t/h)) t|≤
      2*(j !:ℕ)*(2/h)^j := by
  -- The linear argument is dealt with locally away from the pole,
  -- by the global iterated derivative formula for translated reciprocal.
  have hE : (fun x:ℝ=>1/(1+x/h))=(fun x:ℝ=>h/(x+h)) := by
    funext x
    rw [show 1+x/h=(x+h)/h by field_simp <;> ring]
    rw [one_div_div]
  rw [hE]
  have heq : (fun x:ℝ=>h/(x+h))=(fun x:ℝ=>h*(1/(x+h))) := by
    funext x
    simp [div_eq_mul_inv]
  rw [heq]
  change |iteratedDeriv j (fun x:ℝ=> h*(1/(x+h))) t|≤_
  have hdiff:ContDiffAt ℝ j (fun x:ℝ=>1/(x+h)) t := by
    have hne:t+h≠0:=by linarith
    exact contDiffAt_const.div (contDiffAt_id.add contDiffAt_const) hne
  rw [show (fun x:ℝ=>h*(1/(x+h)))=h • (fun x:ℝ=>1/(x+h)) by rfl]
  rw [iteratedDeriv_const_smul_field h (fun x:ℝ=>1/(x+h)),iteratedDeriv_comp_add_const]
  simp only [smul_eq_mul]
  have he := iteratedDerivWithin_one_div (𝕜:=ℝ) j isOpen_univ (x:=t+h) (by simp)
  rw [iteratedDerivWithin_univ] at he
  rw [he,abs_mul,abs_mul,abs_mul,abs_of_pos hh,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity : 0≤((j !:ℕ):ℝ))]
  have hpos:0<t+h:=by linarith
  have hb:(t+h)⁻¹≤2/h:=by
    rw [←one_div]
    exact (div_le_div_iff₀ hpos hh).2 (by linarith)
  rw [zpow_sub₀ (by positivity : t+h≠0),zpow_neg_one,zpow_natCast,div_eq_mul_inv,←inv_pow]
  rw [abs_mul,abs_of_pos (inv_pos.mpr hpos),abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) _)]
  have hm:h*(t+h)⁻¹≤2:=by
    have hb' := mul_le_mul_of_nonneg_left hb hh.le
    rwa [mul_div_cancel₀ _ hh.ne'] at hb'
  calc
    _ = (h*(t+h)⁻¹)*(j !:ℕ)*((t+h)⁻¹)^j := by ring
    _ ≤ _ := by gcongr

#print axioms kernel_reciprocal_derivative
end Erdos287.CompactPole
