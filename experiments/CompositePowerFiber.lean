import CyclicPowerFiberBudget
import Mathlib.Data.Nat.Factorization.Induction
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 250000
/-- The unit root fiber over a composite modulus is bounded by
the product of local prime-power root bounds. -/
theorem composite_unit_power_fiber (n j : ℕ) [NeZero n] (hj : 0 < j)
    (a : (ZMod n)ˣ) :
    (Finset.univ.filter (fun x : (ZMod n)ˣ => x^j=a)).card ≤ (2*j)^n.primeFactors.card := by
  classical
  have h : ∀ n : ℕ, ∀ h : n ≠ 0, ∀ a : (ZMod n)ˣ,
    letI : NeZero n := ⟨h⟩
    (Finset.univ.filter (fun x : (ZMod n)ˣ => x^j=a)).card ≤ (2*j)^n.primeFactors.card := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => simp
    | one =>
      intro h a
      letI : NeZero (1:ℕ) := ⟨h⟩
      have hc := ZMod.card_units_eq_totient 1
      simpa using (Finset.card_filter_le (s := (Finset.univ : Finset (ZMod 1)ˣ)) (fun x => x^j=a)).trans (by simpa using hc.le)
    | prime_pow p e hp he =>
      intro hn a
      letI : NeZero (p^e) := ⟨hn⟩
      rw [Nat.primeFactors_prime_pow he.ne' hp,Finset.card_singleton,pow_one]
      by_cases hp2 : p=2
      · subst p
        exact dyadic_unit_fiber_budget e j hj a
      · exact (odd_prime_power_unit_fiber_budget p e j hp hp2 he hj a).trans (by omega)
    | coprime u v hu hv hcop ihu ihv =>
      intro hn a
      letI : NeZero u := ⟨by omega⟩
      letI : NeZero v := ⟨by omega⟩
      letI : NeZero (u*v) := ⟨hn⟩
      let E : (ZMod (u*v))ˣ ≃* (ZMod u)ˣ × (ZMod v)ˣ :=
        (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
      have hU : Disjoint u.primeFactors v.primeFactors := by
        apply Finset.disjoint_left.mpr
        intro p hp hq
        have hu' := Nat.dvd_of_mem_primeFactors hp
        have hv' := Nat.dvd_of_mem_primeFactors hq
        have hd : p ∣ 1 := by simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hu' hv'
        exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hd
      rw [Nat.primeFactors_mul (by omega : u≠0) (by omega : v≠0),
        Finset.card_union_of_disjoint hU,pow_add]
      exact product_power_fiber_budget E j _ _ a (ihu (by omega) (E a).1) (ihv (by omega) (E a).2)
  exact h n (NeZero.ne n) a

#print axioms composite_unit_power_fiber
end Erdos287
