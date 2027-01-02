import CompactPengSelbergConcrete
import Mathlib.NumberTheory.ArithmeticFunction.Misc
namespace Erdos287.CompactPole
noncomputable section
open Finset Erdos287.Selberg
set_option maxHeartbeats 1000000

theorem compact_squarefree_divisor_card (q:ℕ) (hq:Squarefree q):
    q.divisors.card=2^q.primeFactors.card:=by
  rw [Nat.card_divisors hq.ne_zero,←Finset.prod_const]
  apply prod_congr rfl
  intro p hp
  have H: q.factorization p≤1:=(Nat.squarefree_iff_factorization_le_one hq.ne_zero).mp hq p
  have hn:q.factorization p≠0:=by
    exact Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
  omega

theorem compact_small_stage_coeff_bound (k:ℕ) (N:ℝ) (hk:26≤k)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N) (q:ℕ):
    let S:=compactSmallSieve k N hk hscale
    |expandedCoefficient S (compactSelbergLevel N) q|≤(4:ℝ)^q.primeFactors.card:=by
  let S:=compactSmallSieve k N hk hscale
  change |expandedCoefficient S (compactSelbergLevel N) q|≤(4:ℝ)^q.primeFactors.card
  by_cases h:expandedCoefficient S (compactSelbergLevel N) q=0
  · rw [h,abs_zero];positivity
  · have hs:=expandedCoefficient_support S h
    have hq:=S.squarefree_of_dvd_prodPrimes hs.1
    have hR:= (compact_selberg_level_scales k N hk hscale).1
    have H:=abs_expandedCoefficient_le_divisor_sq S (R:=compactSelbergLevel N) (by omega) q
    rw [compact_squarefree_divisor_card q hq] at H
    push_cast at H
    rw [←pow_mul,Nat.mul_comm q.primeFactors.card 2,pow_mul,show (2:ℝ)^2=4 by norm_num] at H
    exact H
#print axioms compact_small_stage_coeff_bound
end
end Erdos287.CompactPole
