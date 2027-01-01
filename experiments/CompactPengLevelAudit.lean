/- CORRECTION (2027-01-01): the rendered Peng PDF Lemma 4.1 uses b_s + 4δ², not b_s + 4δ. The calculations below involving the linear-cost expression are hypothetical and establish no discrepancy in the paper. See CompactPengCorrectedLevel.lean. -/
import Mathlib.Tactic
namespace Erdos287.CompactPole

/-- Pure parameter audit of Table 2 and Lemma 4.1 of Peng's
December 2026 preprint (26-group row). The displayed factorization
level exceeds the advertised main distribution exponent if interpreted
literally. This is a numerical discrepancy, not a disproof of the
claimed theorem or a claim about the independent 145-group proof. -/
theorem peng26_printed_level_discrepancy :
    (27/50:ℚ) < 5399/10000+4*(1/3200) := by norm_num

theorem peng145_printed_level_fits :
    (53835/100000:ℚ)+4*(1/1000000)<5384/10000 := by norm_num

/-- If the original dimension and simple T-bound are kept, reducing
delta to the available level budget forces the diagonal plus
linear-sieve ideal ratio above 26/7 for every positive sieve level.
A weaker ideal budget with log k ≤ 12 million is sufficient for
this obstruction. -/
theorem peng26_linear_budget_barrier (b d T:ℝ)
    (hb:0<b) (hd:0<d) (hT:0<T)
    (hlevel:b+4*d≤27/50)
    (hTcap:T≤10800000*d) :
    26/7≤26/T+2/b := by
  by_contra! hn
  have h1:26/T<26/7-2/b:=by linarith
  have h2:26*b < (26/7*b-2)*T := by
    have h' := mul_lt_mul_of_pos_right h1 hb
    have he : (2/b)*b=2 := by field_simp
    rw [sub_mul,he] at h'
    have h'' := mul_lt_mul_of_pos_right h' hT
    have he' : 26/T*b*T=26*b := by field_simp
    rwa [he'] at h''
  have hpos:0<26/7*b-2:=by by_contra! hn';nlinarith [mul_nonpos_of_nonpos_of_nonneg hn' hT.le]
  have hcap:T≤2700000*(27/50-b):=by linarith
  have h3:=mul_le_mul_of_nonneg_left hcap hpos.le
  have h4:26*b<(26/7*b-2)*(2700000*(27/50-b)):=h2.trans_le h3
  have h5:0≤(b-(37853909/70200000:ℝ))^2:=sq_nonneg _
  have hpoly : (26/7*b-2)*(2700000*(27/50-b))-26*b =
      -(70200000/7:ℝ)*(b-37853909/70200000)^2 - (3973419719/491400000:ℝ) := by ring
  nlinarith

/-- An alternative budget has enough margin at the arithmetic
parameter level only. It is not a proof that Peng's analytic
estimates are uniform after changing the parameters. -/
theorem peng26_rebudget_numerical_candidate :
    (5392/10000:ℚ)+4*(1999/10000000)<27/50 ∧
    (26:ℚ)*(1+1/100000)/(6000*(1-1/100000)*(1-1/10000000))+
      (2/(5392/10000:ℚ)+3/10000+1/100000)*(1+1/100000)*(1+1/10000000)/
        ((1-1/100000)^2*(1-1/10000000)^2)<26/7 := by norm_num

#print axioms peng26_printed_level_discrepancy
#print axioms peng145_printed_level_fits
#print axioms peng26_linear_budget_barrier
#print axioms peng26_rebudget_numerical_candidate
end Erdos287.CompactPole
