import TerminalParityLogCount
open Classical
open scoped BigOperators
namespace Erdos287

/-- Quantitative sufficient condition for the entire subthreshold
prime band, with L allowed to grow logarithmically in H. -/
theorem mixed_parity_budget (H L:ℕ)
    (hL:0<L) (hH:1024*L^2≤H)
    (hlog:32*(Real.log 4+4)*(L:ℝ)≤Real.log (H:ℝ)):
    16*L≤H/2 ∧ poleBudget (16*L)≤H/2:=by
  have hLr:(1:ℝ)≤L:=by exact_mod_cast hL
  have hHr:(1024:ℝ)*(L:ℝ)^2≤H:=by exact_mod_cast hH
  have hHp:(0:ℝ)<H:=by nlinarith
  have h1:32*L≤H:=by
    have hsq:L≤L^2:=by nlinarith
    omega
  have hbudget: (poleBudget (16*L):ℝ)≤16*(L:ℝ)*Real.exp ((Real.log 4+4)*(16*L:ℕ)):=by
    simpa using pole_budget_upper (16*L)
  have hs:Real.exp ((Real.log 4+4)*(16*L:ℕ))≤Real.sqrt (H:ℝ):=by
    have he:Real.exp ((Real.log 4+4)*(16*L:ℕ))≤Real.exp (Real.log (H:ℝ)/2):=by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hHp]
    convert he using 2 <;> ring
  have hsq:32*(L:ℝ)≤Real.sqrt (H:ℝ):=by
    apply (Real.le_sqrt (by positivity) hHp.le).mpr
    nlinarith
  have hp1:=mul_le_mul_of_nonneg_left hs (by positivity:0≤16*(L:ℝ))
  have hp2:=mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (H:ℝ))
  have hp3:=Real.mul_self_sqrt hHp.le
  have hp4:2*(poleBudget (16*L):ℝ)≤H:=by nlinarith
  have hp5:2*poleBudget (16*L)≤H:=by exact_mod_cast hp4
  exact ⟨by omega,by omega⟩
#print axioms mixed_parity_budget
end Erdos287
