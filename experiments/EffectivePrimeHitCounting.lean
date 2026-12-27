import InteriorRobustAbsorption
open scoped BigOperators
namespace Erdos287

/-- In an arithmetic-progression reserve, a forbidden large-prime
neighbor corresponds to a small cofactor and a prime in a fixed
congruence class modulo K. This exact finite reduction is the
input for a Brun–Titchmarsh estimate, not that estimate itself. -/
theorem neighbor_prime_cofactor (K j M p:ℕ) (hK:0<K)
    (hprime:p.Prime) (hM:K*j+1≤M)
    (hd:p∣K*j+1):
    ∃ t:ℕ,0<t∧t≤M/p∧K*j+1=t*p∧Nat.ModEq K (t*p) 1∧Nat.Coprime t K:=by
  obtain ⟨t,ht⟩:=hd
  have ht0:0<t:=by
    by_contra! h
    have hz:t=0:=by omega
    simp [hz] at ht
  have htM:t≤M/p:=(Nat.le_div_iff_mul_le hprime.pos).mpr (by rw [mul_comm,←ht];exact hM)
  have hmod:Nat.ModEq K (t*p) 1:=by
    rw [mul_comm,←ht]
    simp [Nat.ModEq,Nat.add_mod,Nat.mul_mod]
  have hcop:Nat.Coprime t K:=by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have h1:Nat.gcd t K∣t*p:=dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have h2:Nat.gcd t K∣K*j:=dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    have h3:Nat.gcd t K∣1:=by
      have hh:=Nat.dvd_sub h1 h2
      rw [mul_comm,←ht,show K*j+1-K*j=1 by omega] at hh
      exact hh
    exact Nat.dvd_one.mp h3
  exact ⟨t,ht0,htM,by simpa [mul_comm] using ht,hmod,hcop⟩

/-- If the same prime is larger than K, direct multiple hits
reduce to ordinary cofactor divisibility. -/
theorem direct_prime_cofactor (K j p:ℕ) (hK:0<K) (hp:p.Prime)
    (hbig:K<p) (hd:p∣K*j):p∣j:=by
  exact (hp.dvd_mul.mp hd).resolve_left (fun h=>not_lt_of_ge (Nat.le_of_dvd hK h) hbig)

#print axioms neighbor_prime_cofactor
#print axioms direct_prime_cofactor
end Erdos287
