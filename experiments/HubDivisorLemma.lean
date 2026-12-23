module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.Basic
@[expose] public section
namespace Erdos287

/-- An adjacent pair of integer multiples has coprime cofactor indices. -/
theorem adjacent_cofactor_coprime (a b p q : Nat) (h : a*p+1=b*q) :
    a.Coprime b := by
  have h₁ : a.gcd b ∣ a*p := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left _ _) _
  have h₂ : a.gcd b ∣ a*p+1 := by
    rw [h]
    exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right _ _) _
  have h₃ := Nat.dvd_sub h₂ h₁
  simp only [Nat.add_sub_cancel_left] at h₃
  exact Nat.dvd_one.mp h₃

/-- For a fixed shifted integer at most one eligible prime divisor
    can exceed its square root. Separate factor choices are not
    independent opportunities. -/
theorem unique_hub_partner (N p q : Nat)
    (hp : p.Prime) (hq : q.Prime) (hN : 0<N)
    (hpN : N<p*p) (hqN : N<q*q) (hdp : p∣N) (hdq : q∣N) :
    p=q := by
  by_contra hne
  have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h|h
    · exact hp.ne_one h
    · exact hne h)
  have hdiv := hc.mul_dvd_of_dvd_of_dvd hdp hdq
  have hh := Nat.le_of_dvd hN hdiv
  rcases Nat.le_total p q with h|h
  · have hmul := Nat.mul_le_mul_left p h
    omega
  · have hmul := Nat.mul_le_mul_right q h
    omega

theorem unique_hub_cofactor (N p q a b : Nat)
    (hp : p.Prime) (hq : q.Prime) (hN : 0<N)
    (hpN : N<p*p) (hqN : N<q*q)
    (ha : a*p=N) (hb : b*q=N) : p=q ∧ a=b := by
  have h := unique_hub_partner N p q hp hq hN hpN hqN
    ⟨a,by simpa [Nat.mul_comm] using ha.symm⟩ ⟨b,by simpa [Nat.mul_comm] using hb.symm⟩
  refine ⟨h,?_⟩
  rw [←h,←ha] at hb
  exact Nat.eq_of_mul_eq_mul_right hp.pos hb.symm

#print axioms adjacent_cofactor_coprime
#print axioms unique_hub_partner
#print axioms unique_hub_cofactor
end Erdos287
