module

public import FreshBridge

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

theorem prime_of_cube_order (n F h : Nat)
    (hn : 1 < n) (hF : 1 < F) (hh : 0 < h)
    (hmag : n < F^3)
    (horder : ∀ r : Nat, r.Prime → r ∣ n → F ∣ r-1)
    (hdisc : ∀ j : Nat, j < h →
      (j*j + 4*((n-1)/F/F % h)) % h ≠ (((n-1)/F % F % h)^2) % h) :
    n.Prime := by
  by_contra hnp
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrn : r ∣ n := Nat.minFac_dvd n
  have hrs : r^2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  let s := n/r
  have hnrs : s*r = n := Nat.div_mul_cancel hrn
  have hr2 : 1 < r := hr.one_lt
  have hs2 : 1 < s := by
    by_contra! H
    have hm : s*r ≤ r := by simpa using Nat.mul_le_mul_right r H
    nlinarith only [hm,hnrs,hrs,hr2]
  have hsn : s ∣ n := ⟨r,hnrs.symm⟩
  have hrF : F < r := by
    have := Nat.le_of_dvd (by omega : 0 < r-1) (horder r hr hrn)
    omega
  have hs : s.Prime := by
    by_contra hsp
    let t := s.minFac
    have ht : t.Prime := Nat.minFac_prime (by omega)
    have hts : t ∣ s := Nat.minFac_dvd s
    have htn := dvd_trans hts hsn
    have htF : F < t := by
      have := ht.one_lt
      have := Nat.le_of_dvd (by omega : 0 < t-1) (horder t ht htn)
      omega
    have htsq : t^2 ≤ s := Nat.minFac_sq_le_self (by omega) hsp
    have h1 : F^2 ≤ t^2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : F^2 ≤ s := h1.trans htsq
    have h3 := Nat.mul_le_mul h2 (show F ≤ r by omega)
    have hstrict := Nat.mul_lt_mul_of_pos_left (show F < r by omega) (show 0 < F^2 by positivity)
    nlinarith only [h3, hmag, hnrs]
  have hsF : F < s := by
    have := Nat.le_of_dvd (by omega : 0 < s-1) (horder s hs hsn)
    omega
  obtain ⟨x,hx⟩ := horder r hr hrn
  obtain ⟨y,hy⟩ := horder s hs hsn
  have hrx : r=1+F*x := by omega
  have hsy : s=1+F*y := by omega
  have hxpos : 0 < x := by by_contra! H; simp [show x=0 by omega] at hrx; omega
  have hypos : 0 < y := by by_contra! H; simp [show y=0 by omega] at hsy; omega
  have hnf : n=1+F*(x+y)+F^2*(x*y) := by rw [← hnrs,hrx,hsy]; ring
  have hxy : x*y < F := by
    by_contra! H
    have hmul := Nat.mul_le_mul_left (F^2) H
    nlinarith only [hmul, hmag, hnf]
  have hplus : x+y ≤ x*y+1 := by
    have hx' : x = (x-1)+1 := by omega
    have hy' : y = (y-1)+1 := by omega
    have he : x*y = (x-1)*(y-1)+(x-1)+(y-1)+1 := by
      conv_lhs => rw [hx',hy']
      ring
    omega
  have hsum : x+y < F := by
    by_contra! H
    have he : x*y=F-1 := by omega
    have hp : x+y=F := by omega
    have he' : x*y+1=F := by omega
    nlinarith [show F^2*(x*y+1)=F^3 by rw [he']; ring]
  have hdiv : (n-1)/F = x+y+F*(x*y) := by
    have he : n-1=F*(x+y+F*(x*y)) := by
      have he0 : n=1+F*(x+y+F*(x*y)) := by rw [hnf]; ring
      omega
    rw [he, Nat.mul_div_cancel_left _ (by omega : 0<F)]
  have hc1 : (n-1)/F % F = x+y := by
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum]
  have hc2 : (n-1)/F/F = x*y := by
    rw [hdiv, Nat.add_mul_div_left _ _ (by omega : 0<F),Nat.div_eq_of_lt hsum, zero_add]
  let j := (max x y - min x y) % h
  have hj : j < h := Nat.mod_lt _ hh
  apply hdisc j hj
  rw [hc1,hc2]
  have heq : (max x y-min x y)^2 + 4*(x*y) = (x+y)^2 := by
    rcases le_total x y with h | h
    · rw [max_eq_right h,min_eq_left h]
      have h' : y=x+(y-x) := by omega
      nlinarith only [h',sq_nonneg (y-x)]
    · rw [max_eq_left h,min_eq_right h]
      have h' : x=y+(x-y) := by omega
      nlinarith
  dsimp [j]
  let z := max x y-min x y
  have hz : z%h ≡ z [MOD h] := by simp [Nat.ModEq]
  have hw : x*y%h ≡ x*y [MOD h] := by simp [Nat.ModEq]
  have hu : (x+y)%h ≡ x+y [MOD h] := by simp [Nat.ModEq]
  have hl := (hz.mul hz).add ((Nat.ModEq.refl 4).mul hw)
  have hr := (hu.mul hu).symm
  have he : z*z+4*(x*y) ≡ (x+y)*(x+y) [MOD h] := by simpa [pow_two, z] using (show (max x y-min x y)^2+4*(x*y) ≡ (x+y)^2 [MOD h] from by rw [heq])
  rw [pow_two]; exact hl.trans (he.trans hr)

#print axioms prime_of_cube_order
end Erdos287

namespace Erdos287
theorem prime_of_cube_modular_checks (n f j a fuel h : Nat)
    (hn : 1 < n) (hf : f.Prime)
    (hd : f^(j+1) ∣ n-1) (hb : n-1 < 2^fuel)
    (hmag : n < (f^(j+1))^3) (hh : 0<h)
    (hfull : powModFuel a n fuel (n-1) = 1)
    (hshort : Nat.gcd (powModFuel a n fuel ((n-1)/f)+n-1) n = 1)
    (hdisc : ∀ x : Nat, x<h →
      (x*x+4*((n-1)/f^(j+1)/f^(j+1) % h))%h ≠
      (((n-1)/f^(j+1) % f^(j+1) % h)^2)%h) : n.Prime := by
  apply prime_of_cube_order n (f^(j+1)) h hn
  · exact one_lt_pow₀ hf.one_lt (by omega)
  · exact hh
  · exact hmag
  · intro r hr hrn
    exact primePower_dvd_sub_one_of_witness n r f j a fuel hn hr hf hrn hd hb hfull hshort
  · exact hdisc
#print axioms prime_of_cube_modular_checks
end Erdos287
