import HighQuotientColumnZero
open scoped BigOperators
namespace Erdos287
/-- Above the square-root cutoff, every selected column in one high
row contributes zero to every other row of the high quotient. -/
theorem high_quotient_other_zero (M B p j d r:ℕ)
    (hB:B≤M) (hBsq:M≤B*B) (hp:p.Prime) (hr:r.Prime) (hne:r ≠ p)
    (hpow:B<p^j) (hd:0<d∧d≤M) (hdiv:p^j∣d):
    r^(Nat.log r M-Nat.log r B)∣Nat.lcmUpto M/d := by
  have hval:d.factorization r≤Nat.log r B:=by
    by_contra! hgt
    have hBpow:B<r^(d.factorization r):=by
      have hh:=Nat.lt_pow_succ_log_self hr.one_lt B
      exact hh.trans_le (Nat.pow_le_pow_right hr.pos (by omega))
    have hrdiv:r^(d.factorization r)∣d:=(hr.pow_dvd_iff_le_factorization hd.1.ne').mpr le_rfl
    have hcop:Nat.Coprime (p^j) (r^(d.factorization r)):=
      (((Nat.coprime_primes hp hr).mpr (Ne.symm hne)).pow_left _).pow_right _
    have htotal:=Nat.le_of_dvd hd.1 (hcop.mul_dvd_of_dvd_of_dvd hdiv hrdiv)
    have h1:B*B<p^j*r^(d.factorization r):=by
      calc
        _≤p^j*B:=Nat.mul_le_mul_right _ hpow.le
        _<_:=Nat.mul_lt_mul_of_pos_left hBpow (pow_pos hp.pos _)
    omega
  exact protected_lcm_weight_dvd M r d (Nat.log r B) hr hd hval

/-- Restore high quotient sites of a single row only if their
full row sum vanishes. A maximum passing mask is therefore
zero-free on every actual prime column family in a high row. -/
theorem high_quotient_all_other_rows_zero (M B p j:ℕ) (H:Finset ℕ)
    (hB:B≤M) (hBsq:M≤B*B) (hp:p.Prime)
    (hpow:B<p^j) (hH:∀ d∈H,0<d∧d≤M∧p^j∣d)
    (hpzero:p^(Nat.log p M-Nat.log p B)∣∑ d∈H,Nat.lcmUpto M/d):
    Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈H,Nat.lcmUpto M/d := by
  let N:=∑ d∈H,Nat.lcmUpto M/d
  by_cases hN:N=0
  · change _∣N;rw [hN];exact dvd_zero _
  apply (Nat.factorization_le_iff_dvd (threshold_lcm_divisor_pos M B hB).ne' hN).1
  intro r
  by_cases hr:r.Prime
  · rw [threshold_lcm_divisor_val M B r hB hr]
    apply (hr.pow_dvd_iff_le_factorization hN).1
    by_cases he:r=p
    · simpa [he] using hpzero
    · apply Finset.dvd_sum
      intro d hd
      exact high_quotient_other_zero M B p j d r hB hBsq hp hr he hpow ⟨(hH d hd).1,(hH d hd).2.1⟩ (hH d hd).2.2
  · rw [Nat.factorization_eq_zero_of_not_prime _ hr];exact Nat.zero_le _
#print axioms high_quotient_other_zero
#print axioms high_quotient_all_other_rows_zero
end Erdos287
