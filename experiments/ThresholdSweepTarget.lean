import ThresholdLCMDivisor
open scoped BigOperators
namespace Erdos287
/-- Clearing every digit in the band, together with the high
congruence, is exactly enough for the next cutoff quotient. -/
theorem threshold_band_divisibility (M B C N:ℕ) (hB:B≤M) (hCB:C≤B)
    (hinit:Nat.lcmUpto M/Nat.lcmUpto B∣N)
    (hband:∀ p j:ℕ,p.Prime→0<j→C<p^j→p^j≤B→p^(Nat.log p M-j+1)∣N):
    Nat.lcmUpto M/Nat.lcmUpto C∣N := by
  by_cases hN:N=0
  · rw [hN];exact dvd_zero _
  have hC:C≤M:=hCB.trans hB
  apply (Nat.factorization_le_iff_dvd (threshold_lcm_divisor_pos M C hC).ne' hN).1
  intro p
  by_cases hp:p.Prime
  · rw [threshold_lcm_divisor_val M C p hC hp]
    by_cases h:Nat.log p C=Nat.log p B
    · rw [h,←threshold_lcm_divisor_val M B p hB hp]
      exact (Nat.factorization_le_iff_dvd (threshold_lcm_divisor_pos M B hB).ne' hN).2 hinit p
    · have hlog:Nat.log p C<Nat.log p B:=lt_of_le_of_ne (Nat.log_mono_right hCB) h
      let j:=Nat.log p C+1
      have hj:0<j:=by dsimp [j];omega
      have hjB:p^j≤B:=by
        have hB0:0<B:=by
          by_contra! hB0
          have hb:B=0:=by omega
          rw [hb,Nat.log_zero_right] at hlog
          omega
        apply (Nat.le_log_iff_pow_le hp.one_lt hB0.ne').1
        dsimp [j];omega
      have hjC:C<p^j:=Nat.lt_pow_succ_log_self hp.one_lt _
      have hd: p^(Nat.log p M-j+1)∣N:=hband p j hp hj hjC hjB
      have hjM:j≤Nat.log p M:=Nat.le_log_of_pow_le hp.one_lt (hjB.trans hB)
      have he:Nat.log p M-j+1=Nat.log p M-Nat.log p C:=by dsimp [j] at *;omega
      rw [he] at hd
      exact (hp.pow_dvd_iff_le_factorization hN).1 hd
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
#print axioms threshold_band_divisibility
end Erdos287
