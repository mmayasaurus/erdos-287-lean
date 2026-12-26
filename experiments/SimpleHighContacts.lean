import HighPrimeDisjoint
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Same orientation of consecutive multiples can occur at most once
    if the coprime carrier product exceeds the interval. -/
theorem contact_same_orientation_unique (p q M n m:ℕ)
    (hc:Nat.Coprime p q) (hprod:M<p*q)
    (hn:n<M) (hm:m<M)
    (hpn:p∣n) (hqn:q∣n+1) (hpm:p∣m) (hqm:q∣m+1) : n=m := by
  have impossible (a b:ℕ) (ha:a<M) (hb:b<M) (hlt:a<b)
      (hpa:p∣a) (hqa:q∣a+1) (hpb:p∣b) (hqb:q∣b+1) : False := by
    have hd1 := Nat.dvd_sub hpb hpa
    have hd2 := Nat.dvd_sub hqb hqa
    have he : b+1-(a+1)=b-a := by omega
    rw [he] at hd2
    have hd := hc.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
    omega
  rcases lt_trichotomy n m with h|h|h
  · exact (impossible n m hn hm h hpn hqn hpm hqm).elim
  · exact h
  · exact (impossible m n hm hn h hpm hqm hpn hqn).elim

/-- Opposite orientations cannot both occur when the coprime carrier
    product exceeds twice the interval: the sum of the starts plus
    one would have to be divisible by both carriers. -/
theorem contact_opposite_orientation_impossible (p q M n m:ℕ)
    (hc:Nat.Coprime p q) (hprod:2*M<p*q)
    (hn:n<M) (hm:m<M)
    (hpn:p∣n) (hqn:q∣n+1) (hqm:q∣m) (hpm:p∣m+1) : False := by
  have hd1:p∣n+m+1 := by simpa [Nat.add_assoc] using Nat.dvd_add hpn hpm
  have hd2:q∣n+m+1 := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.dvd_add hqm hqn
  have hd := hc.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hh := Nat.le_of_dvd (by omega : 0<n+m+1) hd
  omega

/-- Across either orientation, the unordered high-prime contact
    determines at most one start in an interval [0,M). -/
theorem high_contact_simple (p q M n m:ℕ)
    (hc:Nat.Coprime p q) (hprod:2*M<p*q)
    (hn:n<M) (hm:m<M)
    (h1:(p∣n ∧ q∣n+1)∨(q∣n ∧ p∣n+1))
    (h2:(p∣m ∧ q∣m+1)∨(q∣m ∧ p∣m+1)) : n=m := by
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact contact_same_orientation_unique p q M n m hc (by omega) hn hm h1.1 h1.2 h2.1 h2.2
  · exact (contact_opposite_orientation_impossible p q M n m hc hprod hn hm h1.1 h1.2 h2.1 h2.2).elim
  · exact (contact_opposite_orientation_impossible p q M m n hc hprod hm hn h2.1 h2.2 h1.1 h1.2).elim
  · exact contact_same_orientation_unique q p M n m hc.symm (by rw [Nat.mul_comm];omega) hn hm h1.1 h1.2 h2.1 h2.2

#print axioms contact_same_orientation_unique
#print axioms contact_opposite_orientation_impossible
#print axioms high_contact_simple
end Erdos287
