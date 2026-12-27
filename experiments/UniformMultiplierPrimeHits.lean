import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- With a fixed carrier multiplier A, a signed contact determines
one reduced residue of the forbidden prime modulo A. -/
theorem multiplier_contact_coprime (A s m P:ℕ) (σ:ℤ)
    (hs:σ=1∨σ= -1) (h:(A:ℤ)*s+σ=m*P):
    A.Coprime m ∧ A.Coprime P := by
  have cop (d:ℕ) (hdA:d∣A) (hdm:d∣m*P):d=1:=by
    have hd1:(d:ℤ)∣(A:ℤ)*s:=dvd_mul_of_dvd_left (by exact_mod_cast hdA) _
    have hd2:(d:ℤ)∣(m:ℤ)*P:=by exact_mod_cast hdm
    have he:(m:ℤ)*P-(A:ℤ)*s=σ:=by linarith
    have hz:=dvd_sub hd2 hd1
    rw [he] at hz
    have hh:(d:ℤ)∣(1:ℤ):=by
      rcases hs with rfl|rfl
      · exact hz
      · simpa using (dvd_neg.mpr hz)
    exact Nat.dvd_one.mp (by exact_mod_cast hh)
  constructor
  · exact Nat.coprime_iff_gcd_eq_one.mpr (cop _ (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _))
  · exact Nat.coprime_iff_gcd_eq_one.mpr (cop _ (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _))

/-- The contact count for a fixed cofactor m injects into the
relevant interval of primes in a single reduced residue class. -/
theorem multiplier_contact_unique_prime (A m s t P Q:ℕ) (σ:ℤ)
    (hA:0<A) (hm:0<m)
    (h1:(A:ℤ)*s+σ=m*P) (h2:(A:ℤ)*t+σ=m*Q):
    (s=t↔P=Q) := by
  constructor
  · intro h;subst t
    exact Nat.eq_of_mul_eq_mul_left hm (by exact_mod_cast (show (m:ℤ)*P=(m:ℤ)*Q by linarith))
  · intro h;subst Q
    exact Nat.eq_of_mul_eq_mul_left hA (by exact_mod_cast (show (A:ℤ)*s=(A:ℤ)*t by linarith))

theorem multiplier_contact_reduced_class (A m s P:ℕ) [NeZero A] (σ:ℤ)
    (h:(A:ℤ)*s+σ=m*P):
    (m:ZMod A)*(P:ZMod A)=(σ:ZMod A) := by
  have hh:=congrArg (fun z:ℤ=>(z:ZMod A)) h
  push_cast at hh
  simpa using hh.symm

#print axioms multiplier_contact_coprime
#print axioms multiplier_contact_unique_prime
#print axioms multiplier_contact_reduced_class
end Erdos287
