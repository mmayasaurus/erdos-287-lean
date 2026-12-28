import ProtectedMultiplierPower
import MixedColumnPartnerMatching
open scoped BigOperators
namespace Erdos287
/-- An odd multiplier times a dyadic factor has no prime power
larger than either factor. This saves a whole factor of d
over the naive product bound. -/
theorem dyadic_odd_power_bound (k t Y:ℕ) (ht:0<t)(htodd:t%2=1)
    (hk:2^k≤Y)(htY:t≤Y):boundedPrimePowers (2^k*t) Y := by
  intro p hp
  have h2: (2:ℕ).Prime:=by decide
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) ht.ne',Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases he:p=2
  · subst p
    have hnot:¬2∣t:=by intro h;have :=Nat.mod_eq_zero_of_dvd h;omega
    rw [Nat.factorization_eq_zero_of_not_dvd hnot,Nat.Prime.factorization_self h2,mul_one,add_zero]
    exact hk
  · have hnot:¬p∣2:=fun hd=>he ((Nat.prime_dvd_prime_iff_eq hp h2).mp hd)
    rw [Nat.factorization_eq_zero_of_not_dvd hnot,mul_zero,zero_add]
    exact small_factor_power_bound t Y ht htY p hp

/-- A smooth multiplier can be reused to place a nearby partner
on a dyadic grid. Choose an odd quotient so the dyadic power
does not combine with the quotient. All prime powers are below
the active layer when the explicit square-root buffer holds. -/
theorem dyadic_nearby_partner (Q s q Y k T:ℕ)
    (hQ:0<Q)(hs:0<s)(hq:0<q)(hk:0<k)
    (hsm:boundedPrimePowers s Y)
    (hlo:2^k≤Q*q)
    (hhi:Q*q/2^k+2≤T)
    (hdt:2^k≤T)(hbuf:Y*T<Q):
    ∃ t:ℕ,0<t∧t%2=1∧t≤T∧
      Q*q≤2^k*t∧2^k*t≤Q*q+2*2^k∧
      (s*(2^k*t))%2=0∧
      (∀ p:ℕ,p.Prime→p^((s*(2^k*t)).factorization p)<Q) := by
  let d:ℕ:=2^k
  let u:=Q*q/d
  let t:=if (u+1)%2=1 then u+1 else u+2
  have hd:0<d:=by dsimp [d];positivity
  have hu: d*u≤Q*q:=Nat.mul_div_le _ _
  have hdu:Q*q<d*(u+1):=by
    have hh:=Nat.div_add_mod (Q*q) d
    have hm:=Nat.mod_lt (Q*q) hd
    dsimp [u]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have ht1:u+1≤t∧t≤u+2:=by dsimp [t];split <;> omega
  have ht0:0<t:=lt_of_lt_of_le (Nat.succ_pos u) ht1.1
  have htodd:t%2=1:=by
    dsimp only [t]
    split <;> omega
  have htT:t≤T:=by exact ht1.2.trans hhi
  have hlt: d*t≤Q*q+2*d:=by
    have hh:=Nat.mul_le_mul_left d ht1.2
    rw [Nat.mul_add,Nat.mul_comm d 2] at hh
    omega
  refine ⟨t,ht0,htodd,htT,(hdu.le.trans (Nat.mul_le_mul_left d ht1.1)),hlt,?_,?_⟩
  · apply Nat.mod_eq_zero_of_dvd
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') _) _
  · intro p hp
    exact ((bounded_prime_powers_mul s (d*t) Y T hs.ne' (Nat.mul_pos hd ht0).ne' hsm (dyadic_odd_power_bound k t T ht0 htodd hdt htT)) p hp).trans_lt hbuf
#print axioms dyadic_odd_power_bound
#print axioms dyadic_nearby_partner
end Erdos287
