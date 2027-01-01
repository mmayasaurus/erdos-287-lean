import XingGlobalEnergyActual
import CosineEnergyDecay
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The rational energy bound transfers to a Gaussian Fourier-product bound. -/
theorem xing_energy_cosine_bound (S:Finset ℕ) (f:ℤ) (E:ℚ)
    (hS:∀ n∈S,0<n)
    (hE:E≤∑ n∈S,((2:ℚ)*(xingDist f n).toNat/n)^2) :
    (∏ n∈S,|Real.cos (Real.pi*((xingDist f n).toNat:ℝ)/n)|)≤
      Real.exp (-(E:ℝ)/2) := by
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
  calc
    _=(∏ n∈S,|Real.cos (Real.pi*x n)|):=by
      apply Finset.prod_congr rfl
      intro n hn
      congr 2
      dsimp [x]
      ring
    _≤Real.exp (-2*∑ n∈S,(x n)^2):=finite_cosine_energy_decay S x hx
    _≤_:=Real.exp_le_exp.mpr (by linarith)

#print axioms xing_energy_cosine_bound
end Erdos287
