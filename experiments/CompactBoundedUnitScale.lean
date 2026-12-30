import CompactTargetProgression
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- A large relative interval contains a multiplier which is odd, is
a unit at every tracked odd prime, and avoids finitely many contacts. -/
theorem bounded_unit_multiplier (A B M:ℕ) (X K:Finset ℕ) (hM:0<M) (hA:0<A)
    (hB:A+(X.card*K.card+1)*(2*M)≤B):
    ∃ t:ℕ,A≤t∧t≤B∧¬2∣t∧(∀ p:ℕ,p.Prime→3≤p→p∣M→¬p∣t) ∧
    ∀ x∈X,0<x→x*t∉K := by
  obtain ⟨F,hF,hprops⟩:=interval_progression_supply A B (2*M) 1 (X.card*K.card) (by omega) (by omega) hB
  obtain ⟨t,ht,havoid⟩:=scaled_progression_avoid F X K (by omega)
  obtain ⟨hla,hha,hm⟩:=hprops t ht
  have he:t=1+2*M*(t/(2*M)):=by have h:=Nat.mod_add_div t (2*M);omega
  refine ⟨t,hla,hha,?_,?_,havoid⟩
  · intro h
    rw [he] at h
    have hh:2∣2*M*(t/(2*M)):=dvd_mul_of_dvd_left (dvd_mul_right 2 M) _
    have h1:2∣1:=(Nat.dvd_add_iff_left hh).mpr h
    omega
  · intro p hp hp3 hpM hd
    rw [he] at hd
    have hh:p∣2*M*(t/(2*M)):=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpM 2) _
    have h1:p∣1:=(Nat.dvd_add_iff_left hh).mpr hd
    have :=Nat.le_of_dvd (by decide:0<1) h1
    omega

theorem scaled_menu_full (p:ℕ) (hp:p.Prime) (A:Finset ℕ) (t:ℕ) (ht:0<t) (hpt:¬p∣t)
    (hA:∀ x:ZMod p,∃ T⊆A,(∑ k∈T,(k:ZMod p)⁻¹)=x):
    ∀ x:ZMod p,∃ T⊆A.image (fun k=>k*t),(∑ k∈T,(k:ZMod p)⁻¹)=x := by
  letI : Fact p.Prime:=⟨hp⟩
  intro x
  have ht0:(t:ZMod p)≠0:=fun h=>hpt ((ZMod.natCast_eq_zero_iff _ _).mp h)
  obtain ⟨V,hV,hx⟩:=hA (x*(t:ZMod p))
  refine ⟨V.image (fun k=>k*t),Finset.image_subset_image hV,?_⟩
  rw [Finset.sum_image (fun a ha b hb hab=>Nat.eq_of_mul_eq_mul_right ht hab)]
  simp only [Nat.cast_mul,mul_inv_rev]
  rw [←Finset.mul_sum,hx]
  change (t:ZMod p)⁻¹ * (x * (t:ZMod p)) = x
  field_simp

theorem odd_scale_preserves_v2 (t k:ℕ) (ht:0<t) (hk:0<k) (hn:¬2∣t):
    (k*t).factorization 2=k.factorization 2 := by
  rw [Nat.factorization_mul hk.ne' ht.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,add_zero]

#print axioms bounded_unit_multiplier
#print axioms scaled_menu_full
#print axioms odd_scale_preserves_v2
end Erdos287.FreeLayerLift
