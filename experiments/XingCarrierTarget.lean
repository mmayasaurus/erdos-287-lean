import XingCarrierDivisorCover
namespace Erdos287
set_option maxHeartbeats 500000
/-- Top up an existing target prime exponent, rather than requiring the base
to be coprime to the target prime. -/
theorem xing_target_carrier (m d q e Y:ℕ) (hm:0<m) (hd:0<d) (hq:q.Prime)
    (hmq:m.factorization q≤e) (hdq:¬q∣d)
    (hmf:∀ p:ℕ,p.Prime→p≠q→p∣m→m.factorization p≤1∧p^2≤Y)
    (hdf:∀ p:ℕ,p.Prime→p≠q→p∣d→d.factorization p≤1∧p^2≤Y)
    (hqe:q^e≤Y) (hY:0<Y):
    boundedPrimePowers (m*d*q^(e-m.factorization q)) Y := by
  intro p hp
  have hq0:q^(e-m.factorization q)≠0:=pow_ne_zero _ hq.ne_zero
  rw [Nat.factorization_mul (mul_ne_zero hm.ne' hd.ne') hq0,
    Nat.factorization_mul hm.ne' hd.ne', Finsupp.add_apply,Finsupp.add_apply,
    hq.factorization_pow]
  by_cases he:p=q
  · subst p
    have hdz:d.factorization q=0:=by
      by_contra hz
      exact hdq (Nat.dvd_of_factorization_pos hz)
    simpa [hdz,Nat.add_sub_of_le hmq] using hqe
  · have hz:(Finsupp.single q (e-m.factorization q)) p=0:=Finsupp.single_eq_of_ne he
    rw [hz,add_zero]
    by_cases hmz:m.factorization p=0
    · by_cases hdz:d.factorization p=0
      · simp [hmz,hdz]; omega
      · have hi:=hdf p hp he (Nat.dvd_of_factorization_pos hdz)
        rw [hmz,zero_add]
        exact (Nat.pow_le_pow_right hp.pos (by omega : d.factorization p≤2)).trans hi.2
    · have hi:=hmf p hp he (Nat.dvd_of_factorization_pos hmz)
      have hj:d.factorization p≤1:=by
        by_cases hz:d.factorization p=0
        · omega
        · exact (hdf p hp he (Nat.dvd_of_factorization_pos hz)).1
      exact (Nat.pow_le_pow_right hp.pos (by omega : m.factorization p+d.factorization p≤2)).trans hi.2

/-- The target prime power is present exactly at the prescribed exponent. -/
theorem xing_target_carrier_exponent (m d q e:ℕ) (hm:0<m) (hd:0<d)
    (hq:q.Prime) (hmq:m.factorization q≤e) (hdq:¬q∣d):
    (m*d*q^(e-m.factorization q)).factorization q=e := by
  have hdz:d.factorization q=0:=by
    by_contra hz
    exact hdq (Nat.dvd_of_factorization_pos hz)
  rw [Nat.factorization_mul (mul_ne_zero hm.ne' hd.ne') (pow_ne_zero _ hq.ne_zero),
    Nat.factorization_mul hm.ne' hd.ne', Finsupp.add_apply,Finsupp.add_apply,
    hq.factorization_pow]
  simp [hdz,Nat.add_sub_of_le hmq]

#print axioms xing_target_carrier
#print axioms xing_target_carrier_exponent
end Erdos287
