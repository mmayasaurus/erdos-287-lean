module
public import ValuationCarry
public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Data.Nat.GCD.BigOperators
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- Upper-layer numerator can be cleared against a local denominator
when the global clearing factor is coprime to the prime power. -/
theorem local_carry_divides (p H N r R B : ℕ)
    (hc : (p^H).Coprime r)
    (he : r*N+p^H*R=p^H*B) :
    p^H ∣ N := by
  have hdiv : p^H ∣ r*N+p^H*R := by rw [he]; exact Nat.dvd_mul_right _ _
  have hprod := (Nat.dvd_add_iff_left (Nat.dvd_mul_right (p^H) R)).mpr hdiv
  exact hc.dvd_of_dvd_mul_left hprod

/-- Successive local carry computations may change denominator by r.
No lower-level prime-free factors are needed in the previous carry. -/
theorem local_carry_step (p H N N' C C' r V : ℕ)
    (hp : 0 < p) (hN : N=p^H*C) (hN' : N'=p^(H+1)*C')
    (he : N'=r*N+p^H*V) :
    p*C'=r*C+V := by
  rw [hN,hN',pow_succ] at he
  have hh : p^H*(p*C')=p^H*(r*C+V) := by
    calc
      _ = (p^H*p)*C' := by ring
      _ = r*(p^H*C)+p^H*V := he
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp _) hh

/-- With a coprime multiplier and nonzero residue, the next layer
cannot be empty. -/
theorem local_carry_forces_layer (p C C' r V : ℕ)
    (hc : p.Coprime r) (hC : ¬p ∣ C)
    (he : p*C'=r*C+V) :
    0 < V := by
  by_contra! h
  have hv : V=0 := Nat.eq_zero_of_le_zero h
  have hd : p ∣ r*C := by rw [hv,Nat.add_zero] at he; rw [← he]; exact Nat.dvd_mul_right _ _
  exact hC (hc.dvd_of_dvd_mul_left hd)

/-- A consecutive run of empty layers cannot consume a small
positive carry, even with coprime changes of local denominator. -/
theorem local_carry_empty_run (p : ℕ) (R : List ℕ) (C B : ℕ)
    (hc : ∀ r ∈ R, p.Coprime r)
    (he : p^R.length*B=R.prod*C) :
    p^R.length ∣ C := by
  have hcop : (p^R.length).Coprime R.prod := by
    apply Nat.Coprime.pow_left
    exact Nat.coprime_list_prod_right_iff.mpr hc
  apply hcop.dvd_of_dvd_mul_left
  rw [← he]; exact Nat.dvd_mul_right _ _

/-- A small positive locally normalized carry forces a further
occupied layer. -/
theorem local_carry_small_forces_layer (p C C' r V : ℕ)
    (hc : p.Coprime r) (hlo : 0 < C) (hhi : C < p)
    (he : p*C'=r*C+V) : 0 < V := by
  apply local_carry_forces_layer p C C' r V hc _ he
  intro h
  exact (not_le_of_gt hhi) (Nat.le_of_dvd hlo h)

/-- A gap of h layers is incompatible with a positive carry smaller
than the required prime power, even after coprime rescaling. -/
theorem local_carry_empty_run_excluded (p : ℕ) (R : List ℕ) (C B : ℕ)
    (hc : ∀ r ∈ R, p.Coprime r)
    (hlo : 0 < C) (hhi : C < p^R.length) :
    p^R.length*B ≠ R.prod*C := by
  intro he
  exact (not_le_of_gt hhi) (Nat.le_of_dvd hlo (local_carry_empty_run p R C B hc he))

#print axioms local_carry_small_forces_layer
#print axioms local_carry_empty_run_excluded
#print axioms local_carry_divides
#print axioms local_carry_step
#print axioms local_carry_forces_layer
#print axioms local_carry_empty_run
end Erdos287
