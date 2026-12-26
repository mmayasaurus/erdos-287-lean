import HighPrimeDisjoint
import Mathlib.NumberTheory.Chebyshev
open scoped BigOperators
namespace Erdos287

/-- An ordinary high prime appears with exponent exactly one in
    the universal interval LCM, so its complementary factor is a unit. -/
theorem high_prime_lcm_complement (M p:ℕ) (hp:p.Prime)
    (hpM:p≤M) (hh:M<p*p) :
    p∣Nat.lcmUpto M ∧ ¬p∣Nat.lcmUpto M/p := by
  have hpd : p∣Nat.lcmUpto M := by
    apply Finset.dvd_lcm
    exact Finset.mem_Icc.mpr ⟨hp.pos,hpM⟩
  refine ⟨hpd,?_⟩
  intro h
  have hfact : (Nat.lcmUpto M).factorization p=1 := by
    rw [Nat.factorization_lcmUpto M hp]
    exact Nat.log_eq_one_iff'.mpr ⟨hpM,hh⟩
  have hd : p^2∣Nat.lcmUpto M := by
    have hh : p*p∣(Nat.lcmUpto M/p)*p := Nat.mul_dvd_mul_right h p
    rw [Nat.div_mul_cancel hpd] at hh
    simpa [pow_two] using hh
  have hv := (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero M)).mp hd
  omega

/-- Nonmultiples disappear upon clearing the universal denominator. -/
theorem high_weight_zero (D p n:ℕ) [Fact p.Prime]
    (hD:p∣D) (hn:0<n) (hnd:n∣D) (hpn:¬p∣n) :
    ((D/n:ℕ):ZMod p)=0 := by
  apply (ZMod.natCast_eq_zero_iff _ _).2
  have hmul : p∣(D/n)*n := by rw [Nat.div_mul_cancel hnd]; exact hD
  exact ((Fact.out:Nat.Prime p).dvd_mul.mp hmul).resolve_right hpn

/-- Multiples normalize to inverse cofactors times the same unit. -/
theorem high_weight_inverse (D p j:ℕ) [Fact p.Prime]
    (hpD:p∣D) (hj:0<j) (hjp:j<p) (hd:p*j∣D) :
    ((D/(p*j):ℕ):ZMod p)=((D/p:ℕ):ZMod p)*(j:ZMod p)⁻¹ := by
  have hp : 0<p := (Fact.out:Nat.Prime p).pos
  have he : (D/(p*j))*j=D/p := by
    apply Nat.eq_of_mul_eq_mul_right hp
    calc
      _ = (D/(p*j))*(p*j) := by ring
      _ = D := Nat.div_mul_cancel hd
      _ = _ := (Nat.div_mul_cancel hpD).symm
  have hh : ((D/(p*j):ℕ):ZMod p)*(j:ZMod p)=((D/p:ℕ):ZMod p) := by rw [←Nat.cast_mul,he]
  have hne : (j:ZMod p)≠0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hjp,ZMod.val_zero] at hval
    omega
  apply (eq_mul_inv_iff_mul_eq₀ hne).2
  exact hh
#print axioms high_prime_lcm_complement
#print axioms high_weight_zero
#print axioms high_weight_inverse
end Erdos287
