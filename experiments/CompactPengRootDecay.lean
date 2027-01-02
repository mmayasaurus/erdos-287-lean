import CompactPengScalePayments
namespace Erdos287.CompactPole

/-- Peng's dyadic separated-power estimate at any retained scale. -/
theorem compact_peng_separated (v a b:ℝ) (e:ℕ)
    (hv:(2:ℝ)^1000≤v) (hab:b≤a)
    (he:(e:ℝ)≤1000*(a-b)) : (2:ℝ)^e*v^b≤v^a := by
  have hv0:0<v:=lt_of_lt_of_le (by positivity) hv
  have hr:(2:ℝ)^e≤v^(a-b):=by
    calc
      _=(2:ℝ)^(e:ℝ):=(Real.rpow_natCast _ _).symm
      _≤(2:ℝ)^((1000:ℝ)*(a-b)):=Real.rpow_le_rpow_of_exponent_le (by norm_num) he
      _=((2:ℝ)^1000)^(a-b):=Real.rpow_natCast_mul (by norm_num) _ _
      _≤_:=Real.rpow_le_rpow (by positivity) hv (by linarith)
  have hm:=mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hv0.le b)
  rw [←Real.rpow_add hv0] at hm
  simpa only [sub_add_cancel] using hm

theorem compact_peng_normalized_root_decay (k:ℕ) (x P:ℝ) (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hP:0<P) (hlog:Real.log P≤(Real.log x)^(1/1000:ℝ)) :
    P*Real.exp (-((Real.log x)^(1/100:ℝ))/4)<1 := by
  have hv:=compact_peng_log_ge_thousand k x (by omega) hx
  have hv0:0<Real.log x:=lt_of_lt_of_le (by positivity) hv
  have hr:=compact_peng_separated (Real.log x) (1/100) (1/1000) 3 hv (by norm_num) (by norm_num)
  norm_num at hr
  calc
    _=Real.exp (Real.log P-((Real.log x)^(1/100:ℝ))/4):=by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hP]
      congr 1
      ring
    _<Real.exp 0:=Real.exp_lt_exp.mpr (by linarith [Real.rpow_pos_of_pos hv0 (1/1000:ℝ)])
    _=1:=Real.exp_zero

theorem compact_peng_box_decay (k:ℕ) (x:ℝ) (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    Real.exp (12*(Real.log x)^(1/100:ℝ)) * Real.exp (-((Real.log x)^(1/30:ℝ))/4) ≤
      Real.exp (-((Real.log x)^(1/100:ℝ))/4) ∧
    Real.exp (12*(Real.log x)^(1/100:ℝ)) * Real.exp (-((Real.log x)^(1/16:ℝ))/40) ≤
      Real.exp (-((Real.log x)^(1/100:ℝ))/4) := by
  have hv:=compact_peng_log_ge_thousand k x (by omega) hx
  have hv0:0≤Real.log x:=le_trans (by positivity) hv
  have hn:=Real.rpow_nonneg hv0 (1/100:ℝ)
  constructor
  · have hr:=compact_peng_separated (Real.log x) (1/30) (1/100) 6 hv (by norm_num) (by norm_num)
    norm_num at hr
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hr:=compact_peng_separated (Real.log x) (1/16) (1/100) 9 hv (by norm_num) (by norm_num)
    norm_num at hr
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
#print axioms compact_peng_normalized_root_decay
#print axioms compact_peng_box_decay
end Erdos287.CompactPole
