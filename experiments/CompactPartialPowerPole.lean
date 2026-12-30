import CompactExactPowerPole
import Mathlib.Data.Nat.Factorization.Basic
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- Exact valuation of a positive grid rational's reduced denominator. -/
theorem grid_den_factorization (p N D:ℕ) (hp:p.Prime) (hN:0<N) (hD:0<D):
    (((N:ℚ)/D).den).factorization p=D.factorization p-N.factorization p := by
  have hden:((N:ℚ)/D).den=D/D.gcd N:=by
    rw [show (N:ℚ)/D=Rat.divInt (N:ℤ) (D:ℤ) by simp [Rat.divInt_eq_div]]
    rw [Rat.divInt_ofNat,Rat.den_mkRat]
    simp [hD.ne']
  rw [hden,Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd hD.ne' hN.ne']
  change D.factorization p-min (D.factorization p) (N.factorization p)=_
  omega

/-- The highest remaining p-power of a row can be computed from its
weighted integer numerator, including partial cancellation. -/
theorem power_grid_den_factorization (p e N C:ℕ) (hp:p.Prime) (hN:0<N) (hC:0<C):
    (((N:ℚ)/(p^e*C:ℕ)).den).factorization p=e+C.factorization p-N.factorization p := by
  rw [grid_den_factorization p N _ hp hN (Nat.mul_pos (pow_pos hp.pos _) hC),
    Nat.factorization_mul (pow_pos hp.pos e).ne' hC.ne',Finsupp.add_apply,Nat.factorization_pow_self hp]

#print axioms grid_den_factorization
#print axioms power_grid_den_factorization
end Erdos287.CompactPole
