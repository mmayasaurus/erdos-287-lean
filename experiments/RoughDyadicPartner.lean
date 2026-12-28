import RoughPartnerContact
import DyadicPartnerConstruction
open scoped BigOperators
namespace Erdos287
/-- No prime-gap hypothesis: the rough progression can be placed
inside the dyadic lower-layer partner window. -/
theorem rough_dyadic_partner (Q q k T H:ℕ)
    (hH:0<H) (hk:0<k)
    (hwide:8*(2*T.sqrt+1)≤H)
    (hhi:Q*q/2^k+210*H+1≤T):
    ∃ t:ℕ,0<t∧Odd t∧t≤T∧
      (∑ p∈t.primeFactors,(1:ℝ)/p)≤1/4∧
      Q*q<2^k*t∧2^k*t≤Q*q+2^k*(210*H+1) := by
  let d:=2^k
  let u:=Q*q/d
  let v:=u/210+1
  have hd:0<d:=by dsimp [d];positivity
  have h1:u<210*v+1:=by
    dsimp [v]
    have hh:=Nat.div_add_mod u 210
    omega
  have h2:∀ i<H,210*(v+i)+1≤u+210*H+1:=by
    intro i hi
    have hh:=Nat.mul_div_le u 210
    dsimp [v]
    omega
  obtain ⟨i,hi,hcost⟩:=rough_partner_supply H v T hH hwide
    (fun i hi=>(h2 i hi).trans hhi)
  let t:=210*(v+i)+1
  have htl:u<t:=by dsimp [t];omega
  have htT:t≤T:=(h2 i hi).trans hhi
  have hto:Odd t:=by exact ⟨105*(v+i),by dsimp [t];omega⟩
  have hdu:Q*q<d*(u+1):=by
    have hh:=Nat.div_add_mod (Q*q) d
    have hm:=Nat.mod_lt (Q*q) hd
    dsimp [u]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hdu':d*u≤Q*q:=Nat.mul_div_le _ _
  have hhi':d*t≤Q*q+d*(210*H+1):=by
    have htbound:t≤u+210*H+1:=h2 i hi
    calc
      d*t≤d*(u+210*H+1):=Nat.mul_le_mul_left d htbound
      _=d*u+d*(210*H+1):=by ring
      _≤_:=Nat.add_le_add_right hdu' _
  exact ⟨t,by omega,hto,htT,hcost,hdu.trans_le (Nat.mul_le_mul_left d (by omega)),hhi'⟩

/-- A suitably tall rough quotient produces a physical lower-layer
partner, with the factor budget for all ordinary contact cofactors. -/
theorem rough_dyadic_physical_contact (Q q s Y k T H:ℕ)
    (hs:0<s) (hk:0<k) (hH:0<H) (hsm:boundedPrimePowers s Y)
    (hwide:8*(2*T.sqrt+1)≤H)
    (hhi:Q*q/2^k+210*H+1≤T) (hdt:2^k≤T) (hbuf:Y*T<Q):
    ∃ t:ℕ,0<t∧Odd t∧t≤T∧
      (∑ p∈t.primeFactors,(1:ℝ)/p)≤1/4∧
      s*(Q*q)<s*(2^k*t)∧s*(2^k*t)≤s*(Q*q)+s*2^k*(210*H+1)∧
      (s*(2^k*t))%2=0∧
      (∀ p:ℕ,p.Prime→p^( (s*(2^k*t)).factorization p)<Q) := by
  obtain ⟨t,ht,ho,htT,hcost,hlo,hhi'⟩:=rough_dyadic_partner Q q k T H hH hk hwide hhi
  have htodd:t%2=1:=by obtain ⟨v,hv⟩:=ho;omega
  refine ⟨t,ht,ho,htT,hcost,Nat.mul_lt_mul_of_pos_left hlo hs,?_,?_,?_⟩
  · calc
      _≤s*(Q*q+2^k*(210*H+1)):=Nat.mul_le_mul_left s hhi'
      _=_:=by ring
  · apply Nat.mod_eq_zero_of_dvd
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') _) _
  · intro p hp
    exact ((bounded_prime_powers_mul s (2^k*t) Y T hs.ne' (Nat.mul_pos (pow_pos (by decide) _) ht).ne' hsm
      (dyadic_odd_power_bound k t T ht htodd hdt htT)) p hp).trans_lt hbuf

#print axioms rough_dyadic_partner
#print axioms rough_dyadic_physical_contact
end Erdos287
