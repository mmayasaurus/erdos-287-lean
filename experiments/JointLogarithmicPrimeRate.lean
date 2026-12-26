import PrimeCountingQuadratic
import Mathlib.Analysis.SpecificLimits.Normed
open Filter Asymptotics
open scoped Topology BigOperators
namespace Erdos287

/-- For every fixed power of r, r^k is eventually dominated
by a constant times 2^r. -/
theorem eventually_poly_le_pow_two (k c:ℕ) :
    ∀ᶠ r:ℕ in atTop,c*r^k≤2^r := by
  have h: (fun r:ℕ=>(r:ℝ)^k)=o[atTop] (fun r=>(2:ℝ)^r):=
    isLittleO_pow_const_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)
  have hh:(fun r:ℕ=>(c:ℝ)*(r:ℝ)^k)=o[atTop] (fun r=>(2:ℝ)^r):=h.const_mul_left _
  filter_upwards [hh.bound (by norm_num : (0:ℝ)<1)] with r hr
  have hnon:0≤(c:ℝ)*(r:ℝ)^k:=by positivity
  have hpos:0≤(2:ℝ)^r:=by positivity
  rw [Real.norm_of_nonneg hnon,Real.norm_of_nonneg hpos,one_mul] at hr
  exact_mod_cast hr

/-- Explicit eventual bounds for r primes ≤r². At scale
M≥2^(2r), the high site budget is ≤2^(2r), and the actual
scale threshold is also ≤2^(2r). -/
theorem eventually_sieved_rate_budget :
    ∀ᶠ r:ℕ in atTop,
      let A:=4*r^3
      let K:=max ((64*A*r)^2) (16*A*2^r)
      16*r*K*A≤2^(2*r) ∧ r*K≤2^(2*r) := by
  filter_upwards [eventually_poly_le_pow_two 12 4194304,eventually_poly_le_pow_two 7 4096,
    eventually_poly_le_pow_two 4 64,eventually_gt_atTop (0:ℕ)] with r hpoly hexp hsmall hr
  dsimp only
  have ht:2^(2*r)=(2^r)^2:=by rw [Nat.mul_comm,pow_mul]
  have hp:1≤2^r:=by
    have h:0<(2:ℕ)^r:=by positivity
    omega
  have hterm₁:16*r*((64*(4*r^3)*r)^2)*(4*r^3)≤2^(2*r):=by
    rw [show 16*r*((64*(4*r^3)*r)^2)*(4*r^3)=4194304*r^12 by ring,ht]
    exact hpoly.trans (by nlinarith)
  have hterm₂:16*r*(16*(4*r^3)*2^r)*(4*r^3)≤2^(2*r):=by
    rw [show 16*r*(16*(4*r^3)*2^r)*(4*r^3)=4096*r^7*2^r by ring,ht,pow_two]
    exact Nat.mul_le_mul_right _ hexp
  have hmain:16*r*max ((64*(4*r^3)*r)^2) (16*(4*r^3)*2^r)*(4*r^3)≤2^(2*r):=by
    rcases le_total ((64*(4*r^3)*r)^2) (16*(4*r^3)*2^r) with h|h
    · rw [max_eq_right h];exact hterm₂
    · rw [max_eq_left h];exact hterm₁
  refine ⟨hmain,?_⟩
  have h1:r*max ((64*(4*r^3)*r)^2) (16*(4*r^3)*2^r)≤16*r*max ((64*(4*r^3)*r)^2) (16*(4*r^3)*2^r)*(4*r^3):=by
    have h0:1≤16*(4*r^3):=by
      have h:0<16*(4*r^3):=by positivity
      omega
    have h2:=Nat.mul_le_mul_right (r*max ((64*(4*r^3)*r)^2) (16*(4*r^3)*2^r)) h0
    rw [one_mul] at h2
    convert h2 using 1 <;> ring
  exact h1.trans hmain
#print axioms eventually_poly_le_pow_two
#print axioms eventually_sieved_rate_budget
end Erdos287
