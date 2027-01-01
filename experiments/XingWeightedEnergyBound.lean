import XingGlobalEnergyActual
import XingWeightedProductBound
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The rational energy bound transfers to a Gaussian Fourier-product bound. -/
theorem xing_weighted_energy_bound (S:Finset ℕ) (f:ℤ) (E:ℚ) (u:ℕ→ℝ) (d:ℝ)
    (hd:0≤d) (hd1:d≤1) (hu:∀ n∈S,d≤u n ∧ u n≤1-d)
    (hS:∀ n∈S,0<n)
    (hE:E≤∑ n∈S,((2:ℚ)*(xingDist f n).toNat/n)^2) :
    ‖∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*Complex.exp (2*(Real.pi:ℂ)*((((xingDist f n).toNat:ℝ)/n:ℝ):ℂ)*Complex.I))‖≤
      Real.exp (-2*d^2*(E:ℝ)) := by
  let x:ℕ→ℝ:=fun n=>(xingDist f n).toNat/n
  have hx:∀ n∈S,|x n|≤1/2:=by
    intro n hn
    have hn0:(0:ℤ)<n:=by exact_mod_cast hS n hn
    have hd:=xing_nearest_half f n hn0
    rw [xing_nearest_dist f n hn0] at hd
    have hnon:0≤xingDist f n:=by rw [←xing_nearest_dist f n hn0]; exact abs_nonneg _
    have hd':2*(xingDist f n).toNat≤n:=by omega
    have hR:(2:ℝ)*(xingDist f n).toNat≤n:=by exact_mod_cast hd'
    have hp:(0:ℝ)<n:=by exact_mod_cast hS n hn
    rw [abs_of_nonneg (by dsimp [x];positivity)]
    dsimp [x]
    apply (div_le_iff₀ hp).mpr
    linarith
  have hE':(E:ℝ)≤∑ n∈S,((2:ℝ)*(xingDist f n).toNat/n)^2:=by
    have hh := (Rat.cast_le (K:=ℝ)).mpr hE
    push_cast at hh
    simpa using hh
  have heq:(∑ n∈S,((2:ℝ)*(xingDist f n).toNat/n)^2)=4*∑ n∈S,(x n)^2:=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp [x]
    ring
  rw [heq] at hE'
  have h:=xing_weighted_product_decay S x u d hd hd1 hx hu
  have he: -8*d^2*∑ n∈S,(x n)^2≤ -2*d^2*(E:ℝ):=by
    nlinarith [mul_le_mul_of_nonneg_left hE' (sq_nonneg d)]
  exact h.trans (Real.exp_le_exp.mpr he)

#print axioms xing_weighted_energy_bound
end Erdos287
