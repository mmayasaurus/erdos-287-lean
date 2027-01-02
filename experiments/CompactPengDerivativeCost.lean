import CompactPengRootQuarter
namespace Erdos287.CompactPole
/-- Dimension-polynomial costs and coefficient products at the
reduced scale. Adapted from Peng Threshold/KernelBudget.lean. -/
theorem compact_peng_dimension_log_bound (k m:ℕ) (hk:26≤k) (hm:m≤6) :
    (k:ℝ)^m≤(2:ℝ)^(3*k^6) := by
  have h1:k^m≤k^6:=Nat.pow_le_pow_right (by omega) hm
  have h2:k^6≤2^(k^6):=Nat.lt_two_pow_self.le
  have h3:2^(k^6)≤2^(3*k^6):=Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast h1.trans (h2.trans h3)

theorem compact_peng_derivative_cost (k j:ℕ) (hk:10^6≤k) (hj:j≤60*k+61) :
    (4*(60*(k:ℝ)+60)+4)^j≤Real.exp ((k:ℝ)^3) ∧
    (4*(60*(k:ℝ)+60)+4)^(j*k)≤Real.exp ((k:ℝ)^4) := by
  have hb:0<4*(60*(k:ℝ)+60)+4:=by positivity
  have hj':j≤121*k:=by omega
  have hb':4*(60*k+60)+4≤484*k:=by omega
  have hm:=Nat.mul_le_mul_right (k^2) (show 58564≤k by omega)
  have hbudget:j*(4*(60*k+60)+4)≤k^3:=by
    calc
      _≤(121*k)*(484*k):=Nat.mul_le_mul hj' hb'
      _=58564*k^2:=by ring
      _≤_:=by convert hm using 1 <;> ring
  have hR:(j:ℝ)*(4*(60*(k:ℝ)+60)+4)≤(k:ℝ)^3:=by exact_mod_cast hbudget
  have hlog:=Real.log_le_self hb.le
  constructor
  · apply (Real.log_le_log_iff (pow_pos hb _) (Real.exp_pos _)).mp
    rw [Real.log_pow,Real.log_exp]
    exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)).trans hR
  · apply (Real.log_le_log_iff (pow_pos hb _) (Real.exp_pos _)).mp
    rw [Real.log_pow,Real.log_exp]
    have hM := mul_le_mul_of_nonneg_right hR (show 0≤(k:ℝ) by positivity)
    have hL:=mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (j*k))
    push_cast at hL ⊢
    nlinarith only [hM,hL]

theorem compact_peng_dyadic_cost_payment (k m p:ℕ) (x:ℝ) (hk:26≤k)
    (hm:m≤6) (hp:p≤k^8)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    (2:ℝ)^(k^m)*(2+Real.log x)^p≤x^(1/10^12:ℝ) := by
  have hlog2:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have hlog:Real.log ((2:ℝ)^(k^m))≤(2:ℝ)^(3*k^6):=by
    rw [Real.log_pow]
    have he:((k^m:ℕ):ℝ)≤(2:ℝ)^(3*k^6):=by
      exact_mod_cast (compact_peng_dimension_log_bound k m hk hm)
    exact (mul_le_of_le_one_right (by positivity) hlog2).trans he
  have hp':p≤2^(k^8+4):=hp.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  exact compact_peng_polylog_payment k p x _ (by omega) hx (one_le_pow₀ (by norm_num)) hlog hp'
#print axioms compact_peng_derivative_cost
#print axioms compact_peng_dyadic_cost_payment
end Erdos287.CompactPole
