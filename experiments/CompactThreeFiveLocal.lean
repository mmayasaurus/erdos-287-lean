import CompactAllPrime7
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
/-- Below the top digit, powers of two furnish a full menu for 3 and 5. -/
def tinyTop (p:ℕ):Finset ℕ := if p=3 then {1,2} else {1,2,4}
theorem tinyTop_full3 : ∀ x:ZMod 3,∃ T∈(tinyTop 3).powerset,(∑ k∈T,(k:ZMod 3)⁻¹)=x := by decide +kernel
theorem tinyTop_full5 : ∀ x:ZMod 5,∃ T∈(tinyTop 5).powerset,(∑ k∈T,(k:ZMod 5)⁻¹)=x := by decide +kernel
theorem tinyTop_full (p:ℕ) (hp:p=3∨p=5) (x:ZMod p):
    ∃ T⊆tinyTop p,(∑ k∈T,(k:ZMod p)⁻¹)=x := by
  rcases hp with rfl|rfl
  · obtain ⟨T,hT,hx⟩:=tinyTop_full3 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=tinyTop_full5 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩

/-- Choose a dyadic scale s with X ≤ (100/21)s < 2X, for X≥9. -/
theorem tiny_dyadic (X:ℕ) (hX:9≤X) :
    ∃ a:ℕ,0<a ∧ 21*X≤100*2^a ∧ 100*2^a<42*X := by
  let a:=Nat.log 2 ((21*X-1)/100)+1
  have hz: (21*X-1)/100≠0:=by omega
  have h1:=Nat.pow_log_le_self 2 hz
  have h2:=Nat.lt_pow_succ_log_self (by decide:1<2) ((21*X-1)/100)
  change (21*X-1)/100<2^a at h2
  have he:2^a=2^(Nat.log 2 ((21*X-1)/100))*2:=by dsimp [a];rw [pow_succ]
  refine ⟨a,by dsimp [a];omega,by omega,?_⟩
  omega

theorem tiny_scaled_full (p:ℕ) (hp:p=3∨p=5) (t:ℕ) (ht:0<t) (hc:¬p∣t) (x:ZMod p):
    ∃ T⊆(tinyTop p).image (fun k=>k*t),(∑ k∈T,(k:ZMod p)⁻¹)=x := by
  have hp':p.Prime:=by rcases hp with rfl|rfl <;> decide
  letI : Fact p.Prime := ⟨hp'⟩
  have ht0:(t:ZMod p)≠0:=by
    intro h; exact hc ((ZMod.natCast_eq_zero_iff _ _).mp h)
  obtain ⟨A,hA,hx⟩:=tinyTop_full p hp (x*(t:ZMod p))
  refine ⟨A.image (fun k=>k*t),Finset.image_subset_image hA,?_⟩
  rw [Finset.sum_image (fun a ha b hb hab=>Nat.eq_of_mul_eq_mul_right ht hab)]
  simp only [Nat.cast_mul,mul_inv_rev]
  rw [←Finset.mul_sum,hx]
  change (t:ZMod p)⁻¹ * (x * (t:ZMod p)) = x
  field_simp

/-- The p=3 menu uses two powers of two. The p=5 menu uses
three coefficients 2,3,4, scaled by a dyadic unit. -/
def tinyFiveEven : Finset ℕ := {2,3,4}
theorem tinyFiveEven_full : ∀ x:ZMod 5,∃ T∈tinyFiveEven.powerset,(∑ k∈T,(k:ZMod 5)⁻¹)=x := by decide +kernel

theorem tinyFive_scaled_full (t:ℕ) (ht:0<t) (hc:¬5∣t) (x:ZMod 5):
    ∃ T⊆tinyFiveEven.image (fun k=>k*t),(∑ k∈T,(k:ZMod 5)⁻¹)=x := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ht0:(t:ZMod 5)≠0:=by
    intro h; exact hc ((ZMod.natCast_eq_zero_iff _ _).mp h)
  obtain ⟨A,hA,hx⟩:=tinyFiveEven_full (x*(t:ZMod 5))
  refine ⟨A.image (fun k=>k*t),Finset.image_subset_image (Finset.mem_powerset.mp hA),?_⟩
  rw [Finset.sum_image (fun a ha b hb hab=>Nat.eq_of_mul_eq_mul_right ht hab)]
  simp only [Nat.cast_mul,mul_inv_rev]
  rw [←Finset.mul_sum,hx]
  change (t:ZMod 5)⁻¹ * (x * (t:ZMod 5)) = x
  field_simp

theorem tiny_five_dyadic (X:ℕ) (hX:25≤X):
    ∃ a:ℕ,0<a ∧ 21*X≤200*2^a ∧ 200*2^a<42*X := by
  let a:=Nat.log 2 ((21*X-1)/200)+1
  have hz: (21*X-1)/200≠0:=by omega
  have h1:=Nat.pow_log_le_self 2 hz
  have h2:=Nat.lt_pow_succ_log_self (by decide:1<2) ((21*X-1)/200)
  change (21*X-1)/200<2^a at h2
  have he:2^a=2^(Nat.log 2 ((21*X-1)/200))*2:=by dsimp [a];rw [pow_succ]
  refine ⟨a,by dsimp [a];omega,by omega,?_⟩
  omega

theorem tiny_power3 (r:ℕ) (hr:2≤r):
    ∃ K:Finset ℕ,K.card≤2 ∧ (∀ k∈K,Even k ∧ 21*3^r≤100*k ∧ 100*k≤94*3^r ∧
      ∀ q:ℕ,q.Prime→3≤q→¬q∣k) ∧ (∀ x:ZMod 3,∃ T⊆K,(∑ k∈T,(k:ZMod 3)⁻¹)=x) := by
  have hX:9≤3^r:=by exact Nat.pow_le_pow_right (by decide:0<3) hr
  obtain ⟨a,ha,hl,hh⟩:=tiny_dyadic (3^r) hX
  let t:=2^a
  have hnd:∀ q:ℕ,q.Prime→3≤q→¬q∣t:=by
    intro q hq h3 hd
    have :=Nat.le_of_dvd (by decide:0<2) (hq.dvd_of_dvd_pow hd)
    omega
  have ht:0<t:=by dsimp [t];positivity
  have hev:Even t:=by
    refine ⟨2^(a-1),?_⟩
    have h:2^a=2^(a-1)*2:=by conv_lhs => rw [←show a-1+1=a by omega,pow_succ]
    dsimp [t];omega
  refine ⟨(tinyTop 3).image (fun k=>k*t),Finset.card_image_le.trans (by decide),?_,tiny_scaled_full 3 (Or.inl rfl) t ht (hnd 3 (by decide) le_rfl)⟩
  intro k hk
  obtain ⟨l,hlk,rfl⟩:=Finset.mem_image.mp hk
  have hm:l=1∨l=2:=by simpa [tinyTop] using hlk
  rcases hm with rfl|rfl
  · refine ⟨by simpa using hev,by simpa [t] using hl,?_,?_⟩
    · dsimp [t];omega
    · simpa using hnd
  · refine ⟨hev.mul_left _,?_,?_,?_⟩
    · dsimp [t];omega
    · dsimp [t];omega
    · intro q hq h3 hd
      rcases hq.dvd_mul.mp hd with h|h
      · have :=Nat.le_of_dvd (by decide:0<2) h;omega
      · exact hnd q hq h3 h

theorem tiny_power5 (r:ℕ) (hr:2≤r):
    ∃ K:Finset ℕ,K.card≤3 ∧ (∀ k∈K,Even k ∧ 21*5^r≤100*k ∧ 100*k≤94*5^r ∧
      ∀ q:ℕ,q.Prime→5≤q→¬q∣k) ∧ (∀ x:ZMod 5,∃ T⊆K,(∑ k∈T,(k:ZMod 5)⁻¹)=x) := by
  have hX:25≤5^r:=by exact Nat.pow_le_pow_right (by decide:0<5) hr
  obtain ⟨a,ha,hl,hh⟩:=tiny_five_dyadic (5^r) hX
  let t:=2^a
  have hnd:∀ q:ℕ,q.Prime→5≤q→¬q∣t:=by
    intro q hq h5 hd
    have :=Nat.le_of_dvd (by decide:0<2) (hq.dvd_of_dvd_pow hd)
    omega
  have ht:0<t:=by dsimp [t];positivity
  have hev:Even t:=by
    refine ⟨2^(a-1),?_⟩
    have h:2^a=2^(a-1)*2:=by conv_lhs => rw [←show a-1+1=a by omega,pow_succ]
    dsimp [t];omega
  refine ⟨tinyFiveEven.image (fun k=>k*t),Finset.card_image_le.trans (by decide),?_,tinyFive_scaled_full t ht (hnd 5 (by decide) le_rfl)⟩
  intro k hk
  obtain ⟨l,hlk,rfl⟩:=Finset.mem_image.mp hk
  have hm:l=2∨l=3∨l=4:=by simpa [tinyFiveEven] using hlk
  refine ⟨hev.mul_left _,?_,?_,?_⟩
  · rcases hm with rfl|rfl|rfl <;> dsimp [t] <;> omega
  · rcases hm with rfl|rfl|rfl <;> dsimp [t] <;> omega
  · intro q hq h5 hd
    rcases hq.dvd_mul.mp hd with h|h
    · have hlpos:0<l:=by omega
      have :=Nat.le_of_dvd hlpos h;omega
    · exact hnd q hq h5 h

#print axioms tiny_power3
#print axioms tiny_power5
#print axioms tiny_dyadic
#print axioms tiny_scaled_full
#print axioms tinyFiveEven_full
end Erdos287.FreeLayerLift
