import ExactDyadicMultiplier
import DescendingCarrierCollision
open scoped BigOperators
namespace Erdos287
theorem odd_prime_factorization_two (p:ℕ) (hp:p.Prime) (hp2:p≠2):p.factorization 2=0:=
  Nat.factorization_eq_zero_of_not_dvd (fun h=>hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)

theorem exact_dyadic_pair_valuations (p j s q e t:ℕ)
    (hp:p.Prime) (hp2:p≠2) (hq:q.Prime) (hq2:q≠2)
    (hs:0<s) (hse:s.factorization 2=1) (ht:0<t) (hto:t%2=1):
    (p^j*(s*q)).factorization 2=1 ∧ (s*(2^e*t)).factorization 2=e+1 := by
  constructor
  · rw [Nat.factorization_mul (pow_pos hp.pos _).ne' (mul_pos hs hq.pos).ne',
      Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      odd_prime_factorization_two p hp hp2,mul_zero,zero_add,
      Nat.factorization_mul hs.ne' hq.pos.ne',Finsupp.add_apply,hse,odd_prime_factorization_two q hq hq2,add_zero]
  · rw [Nat.factorization_mul hs.ne' (mul_pos (pow_pos (by decide:0<2) _) ht).ne',
      Finsupp.add_apply,hse,Nat.factorization_mul (pow_pos (by decide:0<2) _).ne' ht.ne',
      Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      Nat.prime_two.factorization_self,mul_one,factorization_two_of_odd t hto,add_zero]
    omega

theorem dyadic_tag_site_disjoint (A B:Finset ℕ) (u v:ℕ)
    (huv:u≠v) (hA:∀ x∈A,x.factorization 2=u) (hB:∀ x∈B,x.factorization 2=v):
    Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact huv ((hA x hx).symm.trans (hB x hy))

theorem exact_dyadic_distinct_partner_bands (s e t s' e' t':ℕ)
    (hs:0<s) (hs':0<s') (hse:s.factorization 2=1) (hse':s'.factorization 2=1)
    (ht:0<t) (ht':0<t') (hto:t%2=1) (hto':t'%2=1) (he:e≠e'):
    s*(2^e*t)≠s'*(2^e'*t') := by
  have h1: (s*(2^e*t)).factorization 2=e+1:=
    (exact_dyadic_pair_valuations 3 1 s 5 e t (by decide) (by decide) (by decide) (by decide) hs hse ht hto).2
  have h2: (s'*(2^e'*t')).factorization 2=e'+1:=
    (exact_dyadic_pair_valuations 3 1 s' 5 e' t' (by decide) (by decide) (by decide) (by decide) hs' hse' ht' hto').2
  intro hh
  rw [hh,h2] at h1
  exact he (by omega)
#print axioms exact_dyadic_pair_valuations
#print axioms dyadic_tag_site_disjoint
#print axioms exact_dyadic_distinct_partner_bands
end Erdos287
