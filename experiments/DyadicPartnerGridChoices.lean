import DyadicPartnerConstruction
open scoped BigOperators
namespace Erdos287
/-- A whole progression of partners is available for blocking
and contact avoidance, rather than only the nearest one. -/
theorem dyadic_partner_grid_choices (Q s q Y k T H:ℕ)
    (hs:0<s)(hk:0<k)(hsm:boundedPrimePowers s Y)
    (hhi:Q*q/2^k+2*H+2≤T)(hdt:2^k≤T)(hbuf:Y*T<Q):
    ∃ V:Finset ℕ,V.card=H∧∀ x∈V,
      s*(Q*q)<x∧x≤s*(Q*q)+s*(2^k)*(2*H+2)∧x%2=0∧
      (∀ p:ℕ,p.Prime→p^(x.factorization p)<Q) := by
  let d:=2^k
  let u:=Q*q/d
  let t:=if (u+1)%2=1 then u+1 else u+2
  let f:=fun i:ℕ=>s*(d*(t+2*i))
  have hd:0<d:=by dsimp [d];positivity
  have ht1:u+1≤t∧t≤u+2:=by dsimp only [t];split <;> omega
  have ht0:0<t:=lt_of_lt_of_le (Nat.succ_pos u) ht1.1
  have htodd:t%2=1:=by dsimp only [t];split <;> omega
  have hdu:Q*q<d*(u+1):=by
    have hh:=Nat.div_add_mod (Q*q) d
    have hm:=Nat.mod_lt (Q*q) hd
    dsimp [u]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hu:d*u≤Q*q:=Nat.mul_div_le _ _
  have hfinj:Function.Injective f:=by
    intro i j h
    dsimp [f] at h
    have hh:=Nat.eq_of_mul_eq_mul_left hd (Nat.eq_of_mul_eq_mul_left hs h)
    omega
  refine ⟨(Finset.range H).image f,by rw [Finset.card_image_of_injective _ hfinj,Finset.card_range],?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
  have hi':i<H:=Finset.mem_range.mp hi
  have hti0:0<t+2*i:=by omega
  have htiodd:(t+2*i)%2=1:=by omega
  have htbound:t+2*i≤T:=by
    change u+2*H+2≤T at hhi
    omega
  have htl:u+1≤t+2*i:=by omega
  have hth:t+2*i≤u+(2*H+2):=by omega
  have h1:Q*q<d*(t+2*i):=hdu.trans_le (Nat.mul_le_mul_left _ htl)
  have h2:d*(t+2*i)≤Q*q+d*(2*H+2):=by
    have hh:=Nat.mul_le_mul_left d hth
    simp only [Nat.mul_add] at hh hu ⊢
    omega
  refine ⟨Nat.mul_lt_mul_of_pos_left h1 hs,?_,?_,?_⟩
  · dsimp only [f];calc
      _ ≤ s*(Q*q+d*(2*H+2)) := Nat.mul_le_mul_left s h2
      _ = _ := by dsimp [d];ring
  · apply Nat.mod_eq_zero_of_dvd
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') _) _
  · intro p hp
    exact ((bounded_prime_powers_mul s (d*(t+2*i)) Y T hs.ne' (Nat.mul_pos hd hti0).ne' hsm (dyadic_odd_power_bound k (t+2*i) T hti0 htiodd hdt htbound)) p hp).trans_lt hbuf
#print axioms dyadic_partner_grid_choices
end Erdos287
