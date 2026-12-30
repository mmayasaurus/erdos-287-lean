import CompactSmoothSeven
import CompactAllPrime13
open scoped BigOperators
namespace Erdos287.FreeLayerLift
def smallTop (p:ℕ):Finset ℕ := if p=7 then {2,4,6} else {4,6,8,10}
theorem smallTop_full7 : ∀ x:ZMod 7,∃ T∈(smallTop 7).powerset,(∑ k∈T,(k:ZMod 7)⁻¹)=x := by decide +kernel
theorem smallTop_full11 : ∀ x:ZMod 11,∃ T∈(smallTop 11).powerset,(∑ k∈T,(k:ZMod 11)⁻¹)=x := by decide +kernel
theorem smallTop_full (p:ℕ) (hp:p=7∨p=11) (x:ZMod p):
    ∃ T⊆smallTop p,(∑ k∈T,(k:ZMod p)⁻¹)=x := by
  rcases hp with rfl|rfl
  · obtain ⟨T,hT,hx⟩:=smallTop_full7 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=smallTop_full11 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
theorem smallTop_props (p:ℕ) (hp:p=7∨p=11):
    (smallTop p).card≤4 ∧ ∀ k∈smallTop p,Even k ∧ 84*p≤300*k ∧ 100*k≤94*p ∧ 0<k ∧ k<p := by
  rcases hp with rfl|rfl <;> decide
noncomputable def smallBandK (p r:ℕ):Finset ℕ :=
  (smallTop p).image (fun k=>k*smallSmoothT p r)
theorem smallBandK_props (p r:ℕ) (hp:p=7∨p=11) (hr:0<r):
    (smallBandK p r).card≤4 ∧ ∀ k∈smallBandK p r,Even k ∧ 21*p^r≤100*k ∧ 100*k≤94*p^r ∧
      ∀ q:ℕ,q.Prime→p≤q→¬q∣k := by
  have h7:7≤p:=by omega
  have ht:=smallSmoothT_props p r h7 hr
  have he:p^r=p*p^(r-1):=by
    rw [←pow_succ',show r-1+1=r by omega]
  refine ⟨Finset.card_image_le.trans (smallTop_props p hp).1,?_⟩
  intro k hk
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hk
  obtain ⟨hev,hlow,hhi,hlpos,hlt⟩:=(smallTop_props p hp).2 l hl
  refine ⟨hev.mul_right _,?_,?_,?_⟩
  · rw [he]
    have h1:=Nat.mul_le_mul_right (p^(r-1)) hlow
    have h2:=Nat.mul_le_mul_left (100*l) ht.2.2.1
    nlinarith
  · rw [he]
    have h1:=Nat.mul_le_mul_right (p^(r-1)) hhi
    have h2:=Nat.mul_le_mul_left (100*l) ht.2.1
    nlinarith
  · intro q hq hpq hd
    rcases hq.dvd_mul.mp hd with h|h
    · exact (not_le_of_gt (hlt.trans_le hpq)) (Nat.le_of_dvd hlpos h)
    · exact ht.2.2.2 q hq (h7.trans hpq) h
theorem smallBandK_cover (p r:ℕ) (hp:p=7∨p=11) (hr:0<r) (x:ZMod p):
    ∃ T⊆smallBandK p r,(∑ k∈T,(k:ZMod p)⁻¹)=x := by
  have hp':p.Prime:=by rcases hp with rfl|rfl <;> decide
  letI : Fact p.Prime := ⟨hp'⟩
  have h7:7≤p:=by omega
  have ht:=smallSmoothT_props p r h7 hr
  let t:=smallSmoothT p r
  have ht0:(t:ZMod p)≠0:=by
    intro h
    exact ht.2.2.2 p hp' h7 ((ZMod.natCast_eq_zero_iff _ _).mp h)
  obtain ⟨A,hA,hx⟩:=smallTop_full p hp (x*(t:ZMod p))
  refine ⟨A.image (fun k=>k*t),Finset.image_subset_image hA,?_⟩
  rw [Finset.sum_image (fun a ha b hb hab=>Nat.eq_of_mul_eq_mul_right ht.1 hab)]
  simp only [Nat.cast_mul,mul_inv_rev]
  rw [←Finset.mul_sum,hx]
  change (t:ZMod p)⁻¹ * (x * (t:ZMod p)) = x
  field_simp
#print axioms smallBandK_props
#print axioms smallBandK_cover
end Erdos287.FreeLayerLift
