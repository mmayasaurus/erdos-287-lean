import CompactDyadicApprox
import CompactWideRecurrence
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A finite collection with a verified top menu per prime can be lifted
at all digit scales. The size of the collection is not fixed. -/
structure DescendingTopFamily where
  primes : Finset ℕ
  menu : ℕ → Finset ℕ
  cap : ℕ
  prime : ∀ p∈primes,p.Prime
  min_prime : ∀ p∈primes,13≤p
  top_props : ∀ p∈primes,(menu p).card≤cap ∧ ∀ k∈menu p,
    Even k ∧ 49*p≤200*k ∧ 100*k≤90*p ∧ ∀ q:ℕ,q.Prime→p≤q→¬q∣k
  full : ∀ p∈primes,∀ r:ZMod p,∃ T⊆menu p,(∑ k∈T,(k:ZMod p)⁻¹)=r

namespace DescendingTopFamily
noncomputable def smoothT (p r:ℕ) : ℕ :=
  if h:13≤p∧0<r then Classical.choose (smooth_multiplier p r h.1 h.2) else 1

theorem smoothT_props (p r:ℕ) (hp:13≤p) (hr:0<r):
    0<smoothT p r ∧ smoothT p r≤p^(r-1) ∧ 6*p^(r-1)≤7*smoothT p r ∧
      (∀ q:ℕ,q.Prime→13≤q→¬q∣smoothT p r) := by
  simp only [smoothT,dif_pos (show 13≤p∧0<r from ⟨hp,hr⟩)]
  exact Classical.choose_spec (smooth_multiplier p r hp hr)

noncomputable def bandK (F:DescendingTopFamily) (p r:ℕ):Finset ℕ := (F.menu p).image (fun k=>k*smoothT p r)

theorem bandK_props (F:DescendingTopFamily) (p r:ℕ) (hp:p∈F.primes) (hr:0<r):
    (F.bandK p r).card≤F.cap ∧ ∀ k∈F.bandK p r,Even k ∧ 21*p^r≤100*k ∧ 100*k≤90*p^r ∧
      ∀ q:ℕ,q.Prime→p≤q→¬q∣k := by
  have ht:=smoothT_props p r (F.min_prime p hp) hr
  have he:p^r=p*p^(r-1):=by
    rw [←pow_succ',show r-1+1=r by omega]
  refine ⟨Finset.card_image_le.trans (F.top_props p hp).1,?_⟩
  intro k hk
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hk
  obtain ⟨hev,hlow,hhi,hdiv⟩:=(F.top_props p hp).2 l hl
  refine ⟨hev.mul_right _,?_,?_,?_⟩
  · rw [he]
    have h1:=Nat.mul_le_mul_right (6*p^(r-1)) hlow
    have h2:=Nat.mul_le_mul_left (200*l) ht.2.2.1
    nlinarith
  · rw [he]
    have h1:=Nat.mul_le_mul_right (p^(r-1)) hhi
    have h2:=Nat.mul_le_mul_left (100*l) ht.2.1
    nlinarith
  · intro q hq hpq hd
    rcases hq.dvd_mul.mp hd with h|h
    · exact hdiv q hq hpq h
    · exact ht.2.2.2 q hq ((F.min_prime p hp).trans hpq) h

theorem bandK_cover (F:DescendingTopFamily) (p r:ℕ) (hp:p∈F.primes) (hr:0<r) (x:ZMod p):
    ∃ T⊆F.bandK p r,(∑ k∈T,(k:ZMod p)⁻¹)=x := by
  letI : Fact p.Prime := ⟨F.prime p hp⟩
  have ht:=smoothT_props p r (F.min_prime p hp) hr
  let t:=smoothT p r
  have ht0:(t:ZMod p)≠0:=by
    intro h
    exact ht.2.2.2 p (F.prime p hp) (F.min_prime p hp) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  obtain ⟨A,hA,hx⟩:=F.full p hp (x*(t:ZMod p))
  refine ⟨A.image (fun k=>k*t),Finset.image_subset_image hA,?_⟩
  rw [Finset.sum_image (fun a ha b hb hab=>Nat.eq_of_mul_eq_mul_right ht.1 hab)]
  simp only [Nat.cast_mul,mul_inv_rev]
  rw [←Finset.mul_sum,hx]
  change (t:ZMod p)⁻¹ * (x * (t:ZMod p)) = x
  field_simp

#print axioms bandK_props
#print axioms bandK_cover
end DescendingTopFamily
end Erdos287.FreeLayerLift
