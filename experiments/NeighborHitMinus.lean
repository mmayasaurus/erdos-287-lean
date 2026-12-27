import EffectivePrimeHitCounting
open scoped BigOperators
namespace Erdos287
theorem neighbor_prime_cofactor_minus (K j M p:ℕ) (hK:0<K)
    (hj:1<K*j) (hprime:p.Prime) (hM:K*j-1≤M)
    (hd:p∣K*j-1):
    ∃ t:ℕ,0<t∧t≤M/p∧K*j=t*p+1∧Nat.ModEq K (t*p+1) 0∧Nat.Coprime t K:=by
  obtain ⟨t,ht⟩:=hd
  have ht0:0<t:=by
    by_contra! h
    have hz:t=0:=by omega
    simp [hz] at ht
    omega
  have htM:t≤M/p:=(Nat.le_div_iff_mul_le hprime.pos).mpr (by rw [mul_comm,←ht];exact hM)
  have he:K*j=t*p+1:=by rw [mul_comm t p,←ht];omega
  have hmod:Nat.ModEq K (t*p+1) 0:=by
    rw [←he]
    simp [Nat.ModEq,Nat.mul_mod]
  have hcop:Nat.Coprime t K:=by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have h1:Nat.gcd t K∣t*p:=dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have h2:Nat.gcd t K∣K*j:=dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    have h3:Nat.gcd t K∣1:=by
      have hh:=Nat.dvd_sub h2 h1
      rwa [he,show t*p+1-t*p=1 by omega] at hh
    exact Nat.dvd_one.mp h3
  exact ⟨t,ht0,htM,he,hmod,hcop⟩

/-- The cofactor-index map for a fixed t and p is unique; hence
a finite count of prime-form witnesses bounds the effective hits. -/
theorem neighbor_plus_injective (K t p j k:ℕ) (hK:0<K)
    (hj:K*j+1=t*p) (hk:K*k+1=t*p):j=k:=by
  apply Nat.eq_of_mul_eq_mul_left hK
  omega
theorem neighbor_minus_injective (K t p j k:ℕ) (hK:0<K)
    (hj:K*j=t*p+1) (hk:K*k=t*p+1):j=k:=by
  exact Nat.eq_of_mul_eq_mul_left hK (hj.trans hk.symm)
#print axioms neighbor_prime_cofactor_minus
#print axioms neighbor_plus_injective
#print axioms neighbor_minus_injective
end Erdos287
