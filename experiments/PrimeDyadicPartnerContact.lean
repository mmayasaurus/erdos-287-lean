import DyadicPartnerConstruction
import OrdinaryContactProgression
open scoped BigOperators
namespace Erdos287
/-- A prime on the local dyadic grid yields an even, strictly
lower-layer partner with a two-prime slope. This is useful because
the already verified ordinary-contact sieve applies to that slope.
The local prime-supply hypothesis is deliberately explicit. -/
theorem prime_dyadic_partner (Q s q Y k t T L:ℕ)
    (hs:0<s)(hk:0<k)(ht:t.Prime)(ht2:t≠2)
    (hsm:boundedPrimePowers s Y)
    (hdt:2^k≤T)(htT:t≤T)(hbuf:Y*T<Q)
    (hlo:Q*q<2^k*t)(hhi:2^k*t≤Q*q+L):
    let x:=s*(2^k*t)
    Q*(s*q)<x ∧ x≤Q*(s*q)+s*L ∧ x%2=0 ∧
    (∀ r:ℕ,r.Prime → r^(x.factorization r)<Q) := by
  have hodd:t%2=1:=by obtain ⟨z,hz⟩:=ht.odd_of_ne_two ht2; omega
  dsimp
  constructor
  · have hh:=Nat.mul_lt_mul_of_pos_left hlo hs
    nlinarith only [hh]
  constructor
  · have hh:=Nat.mul_le_mul_left s hhi
    nlinarith only [hh]
  constructor
  · apply Nat.mod_eq_zero_of_dvd
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') _) _
  · intro r hr
    exact ((bounded_prime_powers_mul s (2^k*t) Y T hs.ne' (Nat.mul_pos (pow_pos (by decide) _) ht.pos).ne' hsm
      (dyadic_odd_power_bound k t T ht.pos hodd hdt htT)) r hr).trans_lt hbuf
/-- Unlike unrestricted odd quotients, prime dyadic partners
have exactly the slope form needed by the uniform ordinary
contact estimate. -/
theorem prime_dyadic_partner_contact_bound (t e u T K k b D:ℕ)
    (ht:t.Prime)(hk:32≤k)(hX:2^(8*k)≤T/K+1)
    (hK:K≤2^b)(hKT:K≤T)(hmargin:162*D*(b+2)≤k):
    D*((((Finset.Icc 1 K).biUnion (fun m=>signedContactSet (2^e*t) m u T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet (2^e*t) m u T (-1)))).card)≤T :=
  ordinary_contact_actual_slope 2 t e u T K k b D (by decide) ht hk hX hK hKT hmargin
#print axioms prime_dyadic_partner
#print axioms prime_dyadic_partner_contact_bound
end Erdos287
