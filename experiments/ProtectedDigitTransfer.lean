import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
/-- Unit reciprocal reduction from a prime power to its prime. -/
theorem protected_inverse_reduction (p j c:ℕ) (hp:p.Prime) (hj:0<j) (hc:c.Coprime p):
    ZMod.castHom (dvd_pow_self p hj.ne') (ZMod p) ((c:ZMod (p^j))⁻¹)=(c:ZMod p)⁻¹ := by
  letI : Fact p.Prime := ⟨hp⟩
  let f:=ZMod.castHom (dvd_pow_self p hj.ne') (ZMod p)
  have h:=congrArg f (ZMod.coe_mul_inv_eq_one c (hc.pow_right j))
  rw [map_mul,map_natCast,map_one] at h
  have hu: (c:ZMod p)*(c:ZMod p)⁻¹=1:=ZMod.coe_mul_inv_eq_one c hc
  have hne:(c:ZMod p)≠0:=by intro h0;rw [h0,zero_mul] at hu;exact zero_ne_one hu
  apply mul_left_cancel₀ hne
  exact h.trans hu.symm

theorem protected_full_prime_digit (p j:ℕ) (hp:p.Prime) (hj:0<j)
    (J:Finset ℕ) (c:ℕ→ℕ) (hc:∀ q∈J,(c q).Coprime p)
    (h:∀ t:ZMod (p^j),∃ S⊆J,(∑ q∈S,(c q:ZMod (p^j))⁻¹)=t):
    ∀ t:ZMod p,∃ S⊆J,(∑ q∈S,(c q:ZMod p)⁻¹)=t := by
  intro t
  obtain ⟨r,hr⟩:=ZMod.castHom_surjective (dvd_pow_self p hj.ne') t
  obtain ⟨S,hS,hs⟩:=h r
  refine ⟨S,hS,?_⟩
  let f:=ZMod.castHom (dvd_pow_self p hj.ne') (ZMod p)
  have hh:=congrArg f hs
  rw [map_sum,hr] at hh
  rw [←hh]
  apply Finset.sum_congr rfl
  intro q hq
  exact (protected_inverse_reduction p j (c q) hp hj (hc q (hS hq))).symm

/-- Greatest-prime-power carriers belonging to distinct layer sizes
cannot collide, and a later carrier cannot have an earlier power. -/
theorem protected_layer_unique (d p q j k:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hj:d.factorization p=j) (hk:d.factorization q=k)
    (hP:∀ r:ℕ,r.Prime → r ≠ p → r^(d.factorization r)<p^j)
    (hQ:∀ r:ℕ,r.Prime → r ≠ q → r^(d.factorization r)<q^k):
    p=q ∧ j=k := by
  by_cases he:p=q
  · subst q;exact ⟨rfl,hj.symm.trans hk⟩
  · have h1:=hP q hq (Ne.symm he)
    have h2:=hQ p hp he
    rw [hk] at h1
    rw [hj] at h2
    exact False.elim ((not_lt_of_gt h1) h2)

theorem protected_earlier_power_absent (d p q j k:ℕ)
    (hq:q.Prime) (hQ:d.factorization q=k) (hgt:q^k<p^j)
    (hsmall:∀ r:ℕ,r.Prime → r ≠ q → r^(d.factorization r)<q^k)
    (hp:p.Prime):
    d.factorization p<j := by
  by_cases he:p=q
  · subst p
    rw [hQ]
    by_contra! hn
    exact (not_le_of_gt hgt) (Nat.pow_le_pow_right hq.pos hn)
  · have h1:=hsmall p hp he
    by_contra! hn
    exact (not_le_of_gt (h1.trans hgt)) (Nat.pow_le_pow_right hp.pos hn)

#print axioms protected_inverse_reduction
#print axioms protected_full_prime_digit
#print axioms protected_layer_unique
#print axioms protected_earlier_power_absent
end Erdos287
