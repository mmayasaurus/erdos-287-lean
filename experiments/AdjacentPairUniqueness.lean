module
public import Mathlib.Data.Nat.ModEq
@[expose] public section
namespace Erdos287
/-- A fixed pair of coprime divisors cannot generate two distinct
adjacent witnesses in a range shorter than their product. -/
theorem adjacent_pair_unique (p q n m : Nat) (hc : p.Coprime q)
    (hn : n<p*q) (hm : m<p*q) (hp : p∣n) (hq : q∣n+1)
    (hp' : p∣m) (hq' : q∣m+1) : n=m := by
  have h1 : n ≡ m [MOD p] := by
    change n%p=m%p
    rw [Nat.mod_eq_zero_of_dvd hp,Nat.mod_eq_zero_of_dvd hp']
  have h2 : n+1 ≡ m+1 [MOD q] := by
    change (n+1)%q=(m+1)%q
    rw [Nat.mod_eq_zero_of_dvd hq,Nat.mod_eq_zero_of_dvd hq']
  have h3 : n ≡ m [MOD q] := Nat.ModEq.add_right_cancel' 1 h2
  have h4 := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,h3⟩
  change n%(p*q)=m%(p*q) at h4
  simpa [Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hm] using h4
#print axioms adjacent_pair_unique
end Erdos287
