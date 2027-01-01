import XingSignedRowLCM
open scoped BigOperators
namespace Erdos287

/-- A grid-preserving signed exchange has exactly zero mass on
any missing prime-power row of logarithmically bounded height. -/
theorem xing_signed_log_row (S:Finset ℕ) (pos:ℕ→Bool) (M K p e H:ℕ)
    (hp:p.Prime) (he:0<e) (hS:∀ n∈S,0<n∧n≤M) (hK:¬p^e∣K)
    (hH:M/p^e≤H) (hH0:0<H) (hsize:7*(H:ℝ)<Real.log (p:ℝ))
    (hgrid:(xingSignedGridMass S pos).den∣K):
    xingSignedGridMass (S.filter fun n=>p^e∣n) pos=0 := by
  have hHp:(0:ℝ)<H:=by exact_mod_cast hH0
  have hCp:(0:ℝ)<Nat.lcmUpto H:=by exact_mod_cast Nat.lcmUpto_pos H
  have hpsi:=Chebyshev.psi_le_const_mul_self (x:=(H:ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto H] at hpsi
  have h4:Real.log 4 < 2:=by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    have h:=Real.log_lt_sub_one_of_pos (x:=2) (by norm_num) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlog:Real.log (H:ℝ)≤(H:ℝ):=by
    have hh:=Real.log_le_sub_one_of_pos hHp
    linarith
  have hsum:Real.log ((H:ℝ)*(Nat.lcmUpto H:ℝ))<Real.log (p:ℝ):=by
    rw [Real.log_mul hHp.ne' hCp.ne']
    nlinarith [mul_lt_mul_of_pos_right h4 hHp]
  have hprod:(H:ℝ)*(Nat.lcmUpto H:ℝ)<p:=(Real.log_lt_log_iff (mul_pos hHp hCp) (by exact_mod_cast hp.pos)).mp hsum
  exact xing_signed_row_lcm S pos M K p e H hp he hS hK hH (by exact_mod_cast hprod) hgrid

#print axioms xing_signed_log_row
end Erdos287
