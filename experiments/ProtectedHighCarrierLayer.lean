import ProtectedMultiplierPower
open scoped BigOperators
namespace Erdos287
theorem protected_high_carrier_layers (p e s l B L:ℕ)
    (hp:p.Prime) (he:0<e) (hs0:0<s) (hl0:0<l)
    (hs:boundedPrimePowers s B) (hl:l≤L) (hgap:B*L<p^e)
    (hunit:¬p∣s*l):
    (p^e*(s*l)).factorization p=e ∧
    ∀ r:ℕ,r.Prime → r ≠ p → r^((p^e*(s*l)).factorization r)<p^e := by
  have hsn:(s*l)≠0:=(Nat.mul_pos hs0 hl0).ne'
  have hpn:(p^e)≠0:=(pow_pos hp.pos _).ne'
  constructor
  · rw [Nat.factorization_mul hpn hsn,Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.Prime.factorization_self hp,
      mul_one,Nat.factorization_eq_zero_of_not_dvd hunit,add_zero]
  · intro r hr hne
    have hp0:p.factorization r=0:=Nat.factorization_eq_zero_of_not_dvd
      (fun h=>(hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)))
    rw [Nat.factorization_mul hpn hsn,Finsupp.add_apply,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul,hp0,mul_zero,zero_add]
    exact protected_multiplier_below_layer s l B L (p^e) hs0 hl0 hs hl hgap r hr
#print axioms protected_high_carrier_layers
end Erdos287
