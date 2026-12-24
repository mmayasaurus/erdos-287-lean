module
public import ChenSieveMargin
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace Erdos287
/-- Strengthened elementary working bounds from the same Taylor
argument as Chen (4.6); the independent real variable ell
need only be at least one million. -/
theorem chen_ell_reduced (ell : ℝ) (h : (10^6:ℝ)≤ell) :
    (10^15:ℝ)*ell < Real.exp (ell/2) ∧
    (10^15:ℝ)*ell^2 < Real.exp (ell/20) := by
  have hp : 0<ell := by linarith
  have hh1 : (10^15:ℝ)*2^6*720 < ell^5 := by
    have he : (10^15:ℝ)*2^6*720 < (10^6:ℝ)^5 := by norm_num
    exact he.trans_le (pow_le_pow_left₀ (by norm_num) h 5)
  have hh2 : (10^15:ℝ)*20^8*40320 < ell^6 := by
    have he : (10^15:ℝ)*20^8*40320 < (10^6:ℝ)^6 := by norm_num
    exact he.trans_le (pow_le_pow_left₀ (by norm_num) h 6)
  have x1 := Real.pow_div_factorial_le_exp (x:=ell/2) (by positivity) 6
  have x2 := Real.pow_div_factorial_le_exp (x:=ell/20) (by positivity) 8
  constructor
  · apply lt_of_lt_of_le _ x1
    rw [div_pow]
    norm_num [Nat.factorial]
    have hx := mul_lt_mul_of_pos_right hh1 hp
    nlinarith [hx]
  · apply lt_of_lt_of_le _ x2
    rw [div_pow]
    norm_num [Nat.factorial]
    have hx := mul_lt_mul_of_pos_right hh2 (sq_pos_of_pos hp)
    nlinarith [hx]
#print axioms chen_ell_reduced
end Erdos287

namespace Erdos287
/-- Real-variable form of the numerical margin and cutoff
budget may be used by a later analytic formalization. -/
theorem chen_smaller_ell_working (ell : ℝ) (h : (10^6:ℝ)≤ell) :
    0<ell ∧ 10^10*ell<Real.exp (ell/2) ∧
    10^12*ell*1000<Real.exp (ell/2) ∧
    10^15*ell^2<Real.exp (ell/20) := by
  have hp : 0<ell := by linarith
  have hh:=chen_ell_reduced ell h
  exact ⟨hp,by linarith [hh.1],by linarith [hh.1],hh.2⟩
#print axioms chen_smaller_ell_working
end Erdos287

namespace Erdos287
theorem chen_ell_exp_large (ell : ℝ) (h : (10^6:ℝ)≤ell) :
    (2:ℝ)^10000 < Real.exp ell := by
  have h1 : (10000:ℝ)<ell := by linarith
  have he : (2:ℝ)<Real.exp 1 := by
    have hq := Real.quadratic_le_exp_of_nonneg (show (0:ℝ)≤1 by norm_num)
    norm_num at hq
    linarith
  calc
    (2:ℝ)^10000 < (Real.exp 1)^10000 := pow_lt_pow_left₀ he (by norm_num) (by decide)
    _ = Real.exp ((10000:ℕ)*(1:ℝ)) := by rw [Real.exp_natCast_mul]
    _ < Real.exp ell := by simpa using Real.exp_lt_exp.mpr h1
#print axioms chen_ell_exp_large
end Erdos287

namespace Erdos287
/-- The exponential-decay estimates underlying the elementary
window conditions. No prime distribution results are used. -/
theorem chen_ell_decay (ell : ℝ) (h : (10^6:ℝ)≤ell) :
    Real.exp (-Real.exp (ell/2)/1000) < Real.exp (-(10^12:ℝ)*ell) ∧
    Real.exp (-Real.exp ell/1000) < Real.exp (-(10^12:ℝ)*ell) := by
  have hh := (chen_smaller_ell_working ell h).2.2.1
  have hp : 0<ell := by linarith
  have he : Real.exp (ell/2)<Real.exp ell := Real.exp_lt_exp.mpr (by linarith)
  constructor
  · apply Real.exp_lt_exp.mpr
    linarith
  · apply Real.exp_lt_exp.mpr
    linarith
#print axioms chen_ell_decay
end Erdos287

namespace Erdos287
open scoped BigOperators
/-- General finite weighted argument at the end of the sieve:
if every event has at most one success, the total success count
weighted by nonnegative weights cannot exceed the total weight.
This isolates the exact combinatorial principle from the analytic
estimates producing a positive moment margin. -/
theorem weighted_two_success {ι : Type*} (S : Finset ι) (w c : ι → Nat)
    (h : (∑ i∈S,w i)<∑ i∈S,w i*c i) : ∃ i∈S,2≤c i := by
  classical
  by_contra hn
  push Not at hn
  have hh : (∑ i∈S,w i*c i)≤∑ i∈S,w i := by
    apply Finset.sum_le_sum
    intro i hi
    have hc : c i≤1 := by have := hn i hi;omega
    simpa using Nat.mul_le_mul_left (w i) hc
  exact (not_lt_of_ge hh) h
#print axioms weighted_two_success
end Erdos287
