import XingCarrierMultiplicity
import ProtectedMultiplierPower
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The maximum prime powers of Q are a complete divisor cover. -/
theorem xing_prime_power_cover (Q v:ℕ) (hQ:0<Q)
    (hv:∀ p∈Q.primeFactors,p^(Q.factorization p)∣v): Q∣v := by
  rcases eq_or_ne v 0 with rfl|hvn
  · exact dvd_zero _
  apply (Nat.factorization_prime_le_iff_dvd hQ.ne' hvn).mp
  intro p hp
  by_cases h:p∈Q.primeFactors
  · exact (hp.pow_dvd_iff_le_factorization hvn).mp (hv p h)
  · have hz:Q.factorization p=0:=by
      by_contra hn
      exact h (Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_of_factorization_pos hn,hQ.ne'⟩)
    simp [hz]

/-- Any integer whose prime powers are bounded by Y divides an integer
that contains every prime power up to Y. -/
theorem xing_bounded_powers_divide (n Q Y:ℕ) (hn:0<n)
    (hb:boundedPrimePowers n Y)
    (hQ:∀ p k:ℕ,p.Prime→p^k≤Y→p^k∣Q):n∣Q := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd Q n).mpr
  intro p k hp hk
  apply hQ p k hp
  exact (Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hn.ne').mp hk)).trans (hb p hp)

/-- Odd carriers built from two squarefree blocks and a target prime power
have their own prime powers below Y when the other prime factors are ≤ sqrt Y. -/
theorem xing_squarefree_carrier (m d q e Y:ℕ) (hm:0<m) (hd:0<d) (hq:q.Prime)
    (hmq:¬q∣m) (hdq:¬q∣d)
    (hmf:∀ p:ℕ,p.Prime→p∣m→m.factorization p≤1∧p^2≤Y)
    (hdf:∀ p:ℕ,p.Prime→p∣d→d.factorization p≤1∧p^2≤Y)
    (hqe:q^e≤Y) (hY:0<Y):
    boundedPrimePowers (m*d*q^e) Y := by
  intro p hp
  have hq0:q^e≠0:=pow_ne_zero _ hq.ne_zero
  rw [Nat.factorization_mul (mul_ne_zero hm.ne' hd.ne') hq0,
    Nat.factorization_mul hm.ne' hd.ne', Finsupp.add_apply,Finsupp.add_apply,
    hq.factorization_pow]
  by_cases he:p=q
  · subst p
    have hmz:m.factorization q=0:=by
      by_contra hz
      exact hmq (Nat.dvd_of_factorization_pos hz)
    have hdz:d.factorization q=0:=by
      by_contra hz
      exact hdq (Nat.dvd_of_factorization_pos hz)
    simpa [hmz,hdz] using hqe
  · have hz:(Finsupp.single q e) p=0:=Finsupp.single_eq_of_ne he
    rw [hz,add_zero]
    by_cases hmz:m.factorization p=0
    · by_cases hdz:d.factorization p=0
      · simp [hmz,hdz]; omega
      · have hi:=hdf p hp (Nat.dvd_of_factorization_pos hdz)
        rw [hmz,zero_add]
        exact (Nat.pow_le_pow_right hp.pos (by omega : d.factorization p≤2)).trans hi.2
    · have hi:=hmf p hp (Nat.dvd_of_factorization_pos hmz)
      have hj:d.factorization p≤1:=by
        by_cases hz:d.factorization p=0
        · omega
        · exact (hdf p hp (Nat.dvd_of_factorization_pos hz)).1
      exact (Nat.pow_le_pow_right hp.pos (by omega : m.factorization p+d.factorization p≤2)).trans hi.2

#print axioms xing_prime_power_cover
#print axioms xing_bounded_powers_divide
#print axioms xing_squarefree_carrier
end Erdos287
