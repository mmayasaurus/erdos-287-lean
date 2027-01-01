import Mathlib.Tactic
namespace Erdos287.CompactPole
/-!
Pure parameter arithmetic for the bounds in Peng, Proposition 3.1 and
Lemma 4.1 (rendered pp. 5 and 7, hexagon:2612.00039v1).
These are alternative parameter candidates, not a proof that Section 5's
distribution theorem or the explicit far-tail cutoff generalizes to them.
-/
def momentBound (G bs T : ℚ) : ℚ :=
  let u : ℚ := 1/100000
  let eta : ℚ := 1/10000000
  G*(1+u)/(T*(1-u)*(1-eta)) +
    (2/bs+3/10000+u)*(1+u)*(1+eta)/((1-u)^2*(1-eta)^2)

theorem candidate26_moment :
    momentBound 26 (539999/1000000) 2570 < 26/7 := by
  norm_num [momentBound]
theorem candidate145_moment :
    momentBound 145 (5383999/10000000) 52000 < 145/39 := by
  norm_num [momentBound]

theorem candidate26_level :
    (539999/1000000 : ℚ) + 4*(1/3200)^2 < 27/50 := by norm_num
theorem candidate145_level :
    (5383999/10000000 : ℚ) + 4*(1/1000000)^2 < 5384/10000 := by norm_num

theorem candidate26_kernel_budget :
    (2570 : ℚ) < (9/10)*(1/3200)*(69/100)*13250000 := by norm_num
theorem candidate145_kernel_budget :
    (52000 : ℚ) < (9/10)*(1/1000000)*(69/100)*84000000000 := by norm_num

theorem candidate26_kernel_variance :
    (324 : ℚ) / ((69/100)*13250000)^2 < 1/10000000000 := by norm_num
theorem candidate145_kernel_variance :
    (324 : ℚ) / ((69/100)*84000000000)^2 < 1/10000000000 := by norm_num

theorem candidate26_sieve_range :
    (2 : ℚ) < 4*(539999/1000000-1/10000000) ∧
      4*(539999/1000000-1/10000000 : ℚ) < 3 := by norm_num
theorem candidate145_sieve_range :
    (2 : ℚ) < 4*(5383999/10000000-1/10000000) ∧
      4*(5383999/10000000-1/10000000 : ℚ) < 3 := by norm_num

/-- Reduction of the moment/variance budget keeping every published sieve
exponent unchanged. The rest of the analytic proof still needs rechecking. -/
theorem unchanged26_moment :
    momentBound 26 (5399/10000) 2750 < 26/7 := by norm_num [momentBound]

theorem unchanged145_moment :
    momentBound 145 (53835/100000) 59000 < 145/39 := by norm_num [momentBound]

theorem unchanged26_kernel_budget :
    (2750 : ℚ) < (9/10)*(1/3200)*(69/100)*14200000 := by norm_num

theorem unchanged145_kernel_budget :
    (59000 : ℚ) < (9/10)*(1/1000000)*(69/100)*95100000000 := by norm_num

theorem unchanged26_kernel_variance :
    (324 : ℚ) / ((69/100)*14200000)^2 < 1/10000000000 := by norm_num
theorem unchanged145_kernel_variance :
    (324 : ℚ) / ((69/100)*95100000000)^2 < 1/10000000000 := by norm_num

/-- At this variance and truncation budget, the lower and upper ratios
of rectangular integral estimates fit the published eta. -/
theorem kernel_ratio_budget :
    (1-1/10000000000 : ℚ)/(1+1/10000000000) > 1-1/10000000 ∧
    (1+1/10000000000 : ℚ)/(1-1/10000000000) < 1+1/10000000 := by
  norm_num

#print axioms unchanged26_kernel_variance
#print axioms unchanged145_kernel_variance
#print axioms kernel_ratio_budget
#print axioms unchanged26_moment
#print axioms unchanged145_moment
#print axioms unchanged26_kernel_budget
#print axioms unchanged145_kernel_budget
#print axioms candidate26_moment
#print axioms candidate145_moment
#print axioms candidate26_level
#print axioms candidate145_level
#print axioms candidate26_kernel_budget
#print axioms candidate145_kernel_budget
#print axioms candidate26_kernel_variance
#print axioms candidate145_kernel_variance
#print axioms candidate26_sieve_range
#print axioms candidate145_sieve_range
end Erdos287.CompactPole
