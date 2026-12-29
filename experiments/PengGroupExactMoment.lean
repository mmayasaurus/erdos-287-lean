import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Integer hit counts admit a sharper discrete lower second moment
than Cauchy alone, on any interval between successive integers.
This is a pointwise inequality, so it works for all probability weights. -/
theorem integer_moment_tangent (x k:ℕ) :
    (2*(k:ℤ)+1)*x-k*(k+1)  ≤  (x:ℤ)^2 := by
  have hh:(0:ℤ) ≤ ((x:ℤ)-k)*((x:ℤ)-k-1):=by
    by_cases h:k < x
    · apply mul_nonneg <;> omega
    · apply mul_nonneg_of_nonpos_of_nonpos <;> omega
  nlinarith only [hh]

theorem weighted_integer_moment {I:Type*} (S:Finset I) (w:I→ℝ) (x:I→ℕ)
    (k:ℕ) (hw:∀ i∈S,0 ≤ w i) :
    (2*(k:ℝ)+1)*(∑ i∈S,w i*x i)-(k:ℝ)*(k+1)*(∑ i∈S,w i)  ≤ 
      ∑ i∈S,w i*(x i:ℝ)^2 := by
  have he:∀ i∈S, (2*(k:ℝ)+1)*(x i:ℝ)-(k:ℝ)*(k+1) ≤ (x i:ℝ)^2:=by
    intro i hi
    exact_mod_cast integer_moment_tangent (x i) k
  have h := Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (he i hi) (hw i hi))
  calc
    _ = ∑ i∈S,w i*((2*(k:ℝ)+1)*(x i:ℝ)-(k:ℝ)*(k+1)) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _  ≤  _:=h

/-- For the 145-group target of Peng Proposition 3.1, the mean
occupancy per hit group may be enormous. The maximal discrete
correction to the square-of-mean lower moment is only 1/4.
This does not repair the classical half-level gap by itself. -/
theorem discrete_moment_gain_at_most_quarter (mu k:ℝ) :
    (2*k+1)*mu-k*(k+1)  ≤  mu^2+1/4 := by
  nlinarith [sq_nonneg (mu-k-1/2)]

#print axioms integer_moment_tangent
#print axioms weighted_integer_moment
#print axioms discrete_moment_gain_at_most_quarter
end Erdos287
