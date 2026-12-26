import DyadicShortRowBudget
open scoped BigOperators
open Filter
namespace Erdos287
/-- Ordinary Chebyshev suffices to bound every sufficiently large
    dyadic prime band, with a uniform numerical constant. -/
theorem eventually_dyadic_prime_count :
    ∀ᶠ b:ℕ in atTop, ((Nat.primesLE (2^(b+1))).card:ℝ)≤
      6*(2:ℝ)^(b+1)/(b+1:ℝ) := by
  have ht : Tendsto (fun b:ℕ=>(2:ℝ)^(b+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
      (tendsto_add_atTop_nat 1)
  have h := ht.eventually (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  filter_upwards [h] with b hb
  rw [show (2:ℝ)^(b+1)=((2^(b+1):ℕ):ℝ) by push_cast; ring, Nat.floor_natCast] at hb
  rw [Nat.primesLE_card_eq_primeCounting]
  push_cast at hb
  rw [Real.log_pow] at hb
  push_cast at hb
  have hl : (1/2:ℝ)<Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h4 : Real.log 4 + 1≤3 := by rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
  have hpos : (0:ℝ)<(b:ℝ)+1 := by positivity
  have hb' := hb.trans (show (Real.log 4+1)*(2:ℝ)^(b+1)/((↑b+1)*Real.log 2)≤
      6*(2:ℝ)^(b+1)/(↑b+1) by
    apply (div_le_div_iff₀ (by positivity) hpos).2
    have hh : (Real.log 4+1)≤6*Real.log 2 := by linarith
    have hm := mul_le_mul_of_nonneg_right hh (show 0≤(2:ℝ)^(b+1)*(↑b+1) by positivity)
    nlinarith)
  simpa using hb'
#print axioms eventually_dyadic_prime_count
end Erdos287
