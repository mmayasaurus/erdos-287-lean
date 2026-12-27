import InverseBandContactBudget
open scoped BigOperators
namespace Erdos287

/-- For integer powers l<k with l>(1-delta)k, the finite threshold
S(Q)^l≥P^k raises the cofactor cutoff while bounding the band count
by a strictly smaller power of P. This is the numerical bridge
needed for a density-one statement. -/
theorem band_power_threshold_bound (δ:ℝ) (P k l Q:ℕ)
    (hδ:0<δ) (hδ1:δ<1) (hP:1<P) (hl:0<l) (hk:0<k)
    (hgain:(1-δ)*(k:ℝ)<l)
    (hQ:(entropyCount Q)^l<2^l*P^k) :
    ∃ η:ℝ,0<η ∧ η<1 ∧
      (entropyCount Q:ℝ)^(1-δ)≤2*(P:ℝ)^(1-η) := by
  let η:=1-(1-δ)*(k:ℝ)/(l:ℝ)
  have hlR:(0:ℝ)<l:=by exact_mod_cast hl
  have hkR:(0:ℝ)<k:=by exact_mod_cast hk
  have hη:0<η:=by
    dsimp [η]
    have hh: (1-δ)*(k:ℝ)/(l:ℝ)<1:=(div_lt_one hlR).2 hgain
    linarith
  have hη1:η<1:=by
    dsimp [η]
    have h : 0 < (1-δ)*(k:ℝ)/(l:ℝ) := by positivity
    linarith
  refine ⟨η,hη,hη1,?_⟩
  have hS:0<(entropyCount Q:ℝ):=by exact_mod_cast entropy_count_pos Q
  have hPR:0<(P:ℝ):=by exact_mod_cast (show 0<P by omega)
  have hQR:(entropyCount Q:ℝ)^l<(2:ℝ)^l*(P:ℝ)^k:=by exact_mod_cast hQ
  have hlog:=Real.log_lt_log (by positivity : 0<(entropyCount Q:ℝ)^l) hQR
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hlog
  have hSlog:0≤Real.log (entropyCount Q:ℝ):=Real.log_nonneg (by exact_mod_cast entropy_count_pos Q)
  have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hineq:(1-δ)*Real.log (entropyCount Q:ℝ)≤Real.log 2+(1-η)*Real.log P:=by
    have hh: (l:ℝ)*Real.log (entropyCount Q:ℝ) ≤ (l:ℝ)*Real.log 2+(k:ℝ)*Real.log P:=hlog.le
    have hdiv:Real.log (entropyCount Q:ℝ)≤Real.log 2+((k:ℝ)/(l:ℝ))*Real.log P:=by
      have h1:(Real.log (entropyCount Q:ℝ)-Real.log 2)≤(k:ℝ)*Real.log P/(l:ℝ):=by
        apply (le_div_iff₀ hlR).2
        linarith [hh]
      rw [mul_comm (k:ℝ) (Real.log P),mul_div_assoc,mul_comm (Real.log P)] at h1
      linarith
    have hcoef:1-η=(1-δ)*((k:ℝ)/(l:ℝ)):=by dsimp [η];ring
    rw [hcoef]
    calc
      _≤(1-δ)*(Real.log 2+((k:ℝ)/(l:ℝ))*Real.log P):=mul_le_mul_of_nonneg_left hdiv (by linarith)
      _=(1-δ)*Real.log 2+((1-δ)*((k:ℝ)/(l:ℝ)))*Real.log P:=by ring
      _≤_:=add_le_add (show (1-δ)*Real.log 2≤Real.log 2 by nlinarith [mul_nonneg hδ.le hlog2.le]) le_rfl
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hS _) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hPR _))).mp
  rw [Real.log_rpow hS,Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hPR _).ne',Real.log_rpow hPR]
  linarith
#print axioms band_power_threshold_bound
end Erdos287
