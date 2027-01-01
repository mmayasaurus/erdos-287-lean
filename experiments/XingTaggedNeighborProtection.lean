import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- A neighbor divisible by a long tag that is coprime to the
large row prime cannot be a short-cofactor carrier. -/
theorem xing_tag_excludes_short_contact (n T K p m:ℕ)
    (hT:K<T) (hm:0<m) (hmK:m≤K) (hcop:p.Coprime T)
    (hdiv:T∣n) (he:n=m*p):False:=by
  rw [he,mul_comm] at hdiv
  have hd:T∣m:=hcop.symm.dvd_of_dvd_mul_left hdiv
  exact (not_le_of_gt hT) ((Nat.le_of_dvd hm hd).trans hmK)

/-- A pair of fixed coprime tags can protect both neighbors without
any distribution estimate on the ordinary primes. -/
theorem xing_double_tag_contact_free (n L R K p m:ℕ)
    (hL:K<L) (hR:K<R) (hm:0<m) (hmK:m≤K)
    (hcL:p.Coprime L) (hcR:p.Coprime R)
    (hl:L∣n-1) (hr:R∣n+1):n-1≠m*p∧n+1≠m*p:=by
  exact ⟨fun he=>xing_tag_excludes_short_contact _ L K p m hL hm hmK hcL hl he,
    fun he=>xing_tag_excludes_short_contact _ R K p m hR hm hmK hcR hr he⟩

/-- Choose a multiplier class so that A*d sits one above the left
tag and one below the right tag. Every integer in the class is protected. -/
theorem xing_neighbor_tag_class (A L R:ℕ) (hA:0<A) (hL:0<L) (hR:0<R)
    (hLR:L.Coprime R) (hAL:A.Coprime L) (hAR:A.Coprime R):
    ∃ t<L*R,∀ d:ℕ,d≡t [MOD L*R]→L∣A*d-1∧R∣A*d+1 := by
  let D:=L*R
  have hD:0<D:=mul_pos hL hR
  have hcop:A.Coprime D:=hAL.mul_right hAR
  obtain ⟨s,hs⟩:=Nat.chineseRemainder hLR 1 (R-1)
  have hunit: IsUnit (A:ZMod D):=(ZMod.isUnit_iff_coprime A D).mpr hcop
  obtain ⟨u,hu⟩:=hunit
  let t:=((↑u⁻¹:ZMod D)*(s:ZMod D)).val
  haveI:NeZero D:=⟨hD.ne'⟩
  have ht:t<D:=ZMod.val_lt _
  refine ⟨t,ht,?_⟩
  intro d hd
  have hz: (d:ZMod D)=(t:ZMod D):=(ZMod.natCast_eq_natCast_iff d t D).mpr hd
  have hzt:(t:ZMod D)=(↑u⁻¹:ZMod D)*(s:ZMod D):=ZMod.natCast_zmod_val _
  have ha:(A*d:ℕ)≡s [MOD D]:=by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul,hz,hzt,←hu]
    simp [←mul_assoc]
  have hal: A*d≡1 [MOD L]:=(ha.of_dvd (dvd_mul_right L R)).trans hs.1
  have har: A*d≡R-1 [MOD R]:=(ha.of_dvd (dvd_mul_left R L)).trans hs.2
  constructor
  · by_cases hAd:1≤A*d
    · have h:=hal.sub_right hAd (le_refl 1)
      simpa [Nat.ModEq,Nat.dvd_iff_mod_eq_zero] using h
    · have hz:A*d=0:=by omega
      simp [hz]
  · have hh:=har.add_right 1
    have he:R-1+1=R:=by omega
    rw [he] at hh
    simpa [Nat.ModEq,Nat.dvd_iff_mod_eq_zero] using hh

#print axioms xing_tag_excludes_short_contact
#print axioms xing_double_tag_contact_free
#print axioms xing_neighbor_tag_class
end Erdos287
