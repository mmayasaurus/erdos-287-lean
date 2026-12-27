import ReflectionCycleArithmetic
open scoped BigOperators
namespace Erdos287

/-- Squares of primes above three are 1 modulo 24. -/
theorem prime_square_mod24 (p:ℕ) (hp:p.Prime) (h3:3<p):
    p^2%24=1:=by
  have h2:¬2∣p:=by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have h3':¬3∣p:=by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have hr2:p%2≠0:=fun h=>h2 (Nat.dvd_of_mod_eq_zero h)
  have hr3:p%3≠0:=fun h=>h3' (Nat.dvd_of_mod_eq_zero h)
  let r:=p%24
  have hr:r<24:=Nat.mod_lt _ (by decide)
  have hh2:r%2=p%2:=Nat.mod_mod_of_dvd _ (by decide : 2∣24)
  have hh3:r%3=p%3:=Nat.mod_mod_of_dvd _ (by decide : 3∣24)
  have hproof:∀ n:Fin 24,n.val%2≠0→n.val%3≠0→n.val^2%24=1:=by decide +kernel
  have h:=hproof ⟨r,hr⟩ (by simpa [hh2] using hr2) (by simpa [hh3] using hr3)
  simpa [pow_two,Nat.mul_mod,r] using h

theorem prime_even_power_mod24 (p j:ℕ) (hp:p.Prime) (h3:3<p):
    p^(2*j)%24=1:=by
  rw [pow_mul]
  have h:=prime_square_mod24 p hp h3
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,Nat.mul_mod,ih,h]

/-- If all centers are 1 modulo 24 and there are equally many plus
and minus signs, their signed sum is divisible by 24. -/
theorem signed_center_mod24 {k:ℕ} (Q:Fin k→ℕ) (s:Fin k→ℤ)
    (hQ:∀ i,Q i%24=1) (hs:∑ i,s i=0):
    (24:ℤ)∣∑ i,s i*(Q i:ℤ):=by
  have hi:∀ i,(24:ℤ)∣s i*((Q i:ℤ)-1):=by
    intro i
    have hh:24∣Q i-1:=by
      apply Nat.dvd_of_mod_eq_zero
      have h:=hQ i
      omega
    have hq:1≤Q i:=by have h:=hQ i;omega
    have hhi:(24:ℤ)∣(Q i:ℤ)-1:=by exact_mod_cast hh
    exact dvd_mul_of_dvd_right hhi _
  have hd:(24:ℤ)∣∑ i,s i*((Q i:ℤ)-1):=Finset.dvd_sum (fun i _=>hi i)
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hs,sub_zero] at hd
  exact hd

/-- Short even reflection cycles in even prime powers have exact
zero discrepancy, not just a bounded near-collision. -/
theorem reflection_small_discrepancy_exact {k:ℕ} (Q:Fin k→ℕ) (s:Fin k→ℤ)
    (hQ:∀ i,Q i%24=1) (hs:∑ i,s i=0)
    (hclose:|∑ i,s i*(Q i:ℤ)|<24):
    ∑ i,s i*(Q i:ℤ)=0:=by
  obtain ⟨j,hj⟩:=signed_center_mod24 Q s hQ hs
  rw [hj,abs_mul] at hclose
  norm_num at hclose
  have h:j=0:=hclose
  simp [hj,h]
#print axioms prime_square_mod24
#print axioms prime_even_power_mod24
#print axioms signed_center_mod24
#print axioms reflection_small_discrepancy_exact
end Erdos287
