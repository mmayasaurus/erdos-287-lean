import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
namespace Erdos287.CompactPole
open scoped BigOperators

/-- Uniform product derivative estimate, allowing two different scales.
The actual smooth cutoff and reciprocal primitive each require
their own derivative estimates; this lemma combines them without
introducing another order-dependent loss beyond the binomial factor. -/
theorem kernel_leibniz_bound (f g:ℝ→ℝ) (x A B R S:ℝ) (n:ℕ)
    (hA:0≤A) (hB:0≤B) (hR:0≤R) (hS:0≤S)
    (hf:ContDiffAt ℝ n f x) (hg:ContDiffAt ℝ n g x)
    (hF:∀ i≤n, |iteratedDeriv i f x|≤A*R^i)
    (hG:∀ i≤n, |iteratedDeriv i g x|≤B*S^i) :
    |iteratedDeriv n (fun t=>f t*g t) x|≤A*B*(R+S)^n := by
  rw [iteratedDeriv_fun_mul hf hg]
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), |(n.choose i:ℝ)*iteratedDeriv i f x*iteratedDeriv (n-i) g x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n+1), (A*B)*((n.choose i:ℝ)*R^i*S^(n-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin:i≤n:=by simpa using (Finset.mem_range.mp hi)
      have h := mul_le_mul (hF i hin) (hG (n-i) (by omega)) (abs_nonneg _) (mul_nonneg hA (pow_nonneg hR _))
      have hC := mul_le_mul_of_nonneg_left h (show 0≤(n.choose i:ℝ) by positivity)
      rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤(n.choose i:ℝ) by positivity)]
      convert hC using 1 <;> ring
    _ = _ := by
      rw [←Finset.mul_sum,add_pow]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring

#print axioms kernel_leibniz_bound
end Erdos287.CompactPole
