import CompactPartialPowerPole
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

theorem den_factorization_add_le (r s:ℚ) (p:ℕ) (hp:p.Prime):
    (r+s).den.factorization p≤max (r.den.factorization p) (s.den.factorization p) := by
  have h: (r+s).den.factorization≤(r.den.lcm s.den).factorization:=
    (Nat.factorization_le_iff_dvd (r+s).den_ne_zero (Nat.lcm_ne_zero r.den_ne_zero s.den_ne_zero)).mpr (Rat.add_den_dvd_lcm _ _)
  have h' := h p
  rw [Nat.factorization_lcm r.den_ne_zero s.den_ne_zero] at h'
  exact h'

theorem den_factorization_sub_le (r s:ℚ) (p:ℕ) (hp:p.Prime):
    (r-s).den.factorization p≤max (r.den.factorization p) (s.den.factorization p) := by
  have h: (r-s).den.factorization≤(r.den.lcm s.den).factorization:=
    (Nat.factorization_le_iff_dvd (r-s).den_ne_zero (Nat.lcm_ne_zero r.den_ne_zero s.den_ne_zero)).mpr (Rat.sub_den_dvd_lcm _ _)
  have h' := h p
  rw [Nat.factorization_lcm r.den_ne_zero s.den_ne_zero] at h'
  exact h'

/-- A strict maximum cannot be cancelled by summing a lower layer. -/
theorem den_factorization_strict_max (r s:ℚ) (p:ℕ) (hp:p.Prime)
    (h:s.den.factorization p<r.den.factorization p):
    (r+s).den.factorization p=r.den.factorization p := by
  have hu:=den_factorization_add_le r s p hp
  have hl:=den_factorization_sub_le (r+s) s p hp
  rw [add_sub_cancel_right] at hl
  omega

/-- Partial cancellation is fatal if the reduced row has greater
valuation than every other row. -/
theorem partial_power_row_survival (p e N C:ℕ) (y:ℚ) (hp:p.Prime) (hN:0<N) (hC:0<C)
    (h:y.den.factorization p<e+C.factorization p-N.factorization p):
    (((N:ℚ)/(p^e*C:ℕ))+y).den.factorization p=e+C.factorization p-N.factorization p := by
  have he:=power_grid_den_factorization p e N C hp hN hC
  rw [←he] at h ⊢
  exact den_factorization_strict_max _ _ _ hp h
#print axioms partial_power_row_survival
end Erdos287.CompactPole
