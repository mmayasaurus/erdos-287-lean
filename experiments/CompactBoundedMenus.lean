import CompactEvenMenuSupply
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def boundedK (p r : ℕ) : Finset ℕ :=
  if p=13 then
    if r=1 then {4,6,8,10} else if r=2 then {36,40,42,44,48,50}
    else if r=3 then {462,464,466,470,472,474} else if r=4 then {5998,6000,6002,6008,6010} else {77978,77980,77982,77984}
  else if p=17 then
    if r=1 then {4,6,8,10,12} else if r=2 then {62,64,66,70,72,74}
    else if r=3 then {1032,1034,1036,1038,1042,1044} else if r=4 then {17540,17542,17546,17548,17552,17554} else {298184,298254,298188,298190,298192}
  else if p=19 then
    if r=1 then {4,6,8,10,12} else if r=2 then {80,82,84,86,88}
    else if r=3 then {1442,1446,1448,1450,1452,1454} else if r=4 then {27368,27372,27374,27376,27380} else {520034,519998,520038,520002,520004}
  else
    if r=1 then {6,8,10,12,14,16} else if r=2 then {112,116,118,120,122,124}
    else if r=3 then {2556,2558,2560,2562,2564} else if r=4 then {58768,58770,58772,58774,58776} else {1351716,1351672,1351674,1351676,1351678,1351634}

theorem bounded_small_props :
  ∀ p∈evenBasePrimes, ∀ r∈Finset.Icc 1 5, (boundedK p r).card ≤ 6 ∧
    ∀ k∈boundedK p r, Even k ∧ 21*p^r ≤ 100*k ∧ 100*k ≤ 90*p^r ∧
    ∀ q∈evenBasePrimes, ¬q∣k := by decide +kernel

def crtK (p : ℕ) : Finset ℕ :=
  if p=13 then {52004,22288,185726,156010}
  else if p=17 then {5682,73854,142026,17044,85216}
  else if p=19 then {127076,147408,167740,188072,15250}
  else {46190,180558,121772,62986,4200,138568}

theorem crtK_props : ∀ p∈evenBasePrimes, (crtK p).card ≤ 6 ∧
    ∀ k∈crtK p, Even k ∧ k<193154 ∧ (∀ q∈evenBasePrimes, ¬q∣k) := by decide +kernel

theorem modulus_dvd : ∀ q∈evenBasePrimes, q∣193154 := by decide +kernel

def shiftK (p r : ℕ) : ℕ := 193154*((21*p^r)/(100*193154)+1)

def bandK (p r : ℕ) : Finset ℕ :=
  if r≤5 then boundedK p r else (crtK p).image (fun k=>k+shiftK p r)

theorem bandK_props (p r : ℕ) (hp:p∈evenBasePrimes) (hr:0<r) :
    (bandK p r).card ≤ 6 ∧
    ∀ k∈bandK p r, Even k ∧ 21*p^r ≤ 100*k ∧ 100*k ≤ 90*p^r ∧
    ∀ q∈evenBasePrimes, ¬q∣k := by
  by_cases h:r≤5
  · simpa [bandK,h] using bounded_small_props p hp r (Finset.mem_Icc.mpr ⟨by omega,h⟩)
  simp only [bandK,if_neg h]
  refine ⟨(Finset.card_image_le).trans (crtK_props p hp).1,?_⟩
  intro k hk
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hk
  obtain ⟨hev,htb,hnd⟩:=(crtK_props p hp).2 t ht
  have hshift:Even (shiftK p r):=by unfold shiftK; exact Even.mul_right (by decide) _
  have hpmin:=evenBaseMin p hp
  have hpow:13^6≤p^r:= (Nat.pow_le_pow_left hpmin 6).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hdiv:=Nat.mod_add_div (21*p^r) (100*193154)
  have hrem:=Nat.mod_lt (21*p^r) (by decide : 0<100*193154)
  refine ⟨hev.add hshift,?_,?_,?_⟩
  · unfold shiftK
    omega
  · unfold shiftK
    omega
  · intro q hq hd
    have hs:q∣shiftK p r:=dvd_mul_of_dvd_left (modulus_dvd q hq) _
    exact hnd q hq ((Nat.dvd_add_iff_left hs).mpr hd)

#print axioms bandK_props
theorem small_cover13_1 : ∀ x:ZMod 13, ∃ T∈(boundedK 13 1).powerset, (∑ k∈T,(k:ZMod 13)⁻¹)=x := by decide +kernel
theorem small_cover13_2 : ∀ x:ZMod 13, ∃ T∈(boundedK 13 2).powerset, (∑ k∈T,(k:ZMod 13)⁻¹)=x := by decide +kernel
theorem small_cover13_3 : ∀ x:ZMod 13, ∃ T∈(boundedK 13 3).powerset, (∑ k∈T,(k:ZMod 13)⁻¹)=x := by decide +kernel
theorem small_cover13_4 : ∀ x:ZMod 13, ∃ T∈(boundedK 13 4).powerset, (∑ k∈T,(k:ZMod 13)⁻¹)=x := by decide +kernel
theorem small_cover13_5 : ∀ x:ZMod 13, ∃ T∈(boundedK 13 5).powerset, (∑ k∈T,(k:ZMod 13)⁻¹)=x := by decide +kernel
theorem crt_cover13 : ∀ x:ZMod 13, ∃ T∈(crtK 13).powerset, (∑ k∈T,(k:ZMod 13)⁻¹)=x := by decide +kernel
theorem small_cover17_1 : ∀ x:ZMod 17, ∃ T∈(boundedK 17 1).powerset, (∑ k∈T,(k:ZMod 17)⁻¹)=x := by decide +kernel
theorem small_cover17_2 : ∀ x:ZMod 17, ∃ T∈(boundedK 17 2).powerset, (∑ k∈T,(k:ZMod 17)⁻¹)=x := by decide +kernel
theorem small_cover17_3 : ∀ x:ZMod 17, ∃ T∈(boundedK 17 3).powerset, (∑ k∈T,(k:ZMod 17)⁻¹)=x := by decide +kernel
theorem small_cover17_4 : ∀ x:ZMod 17, ∃ T∈(boundedK 17 4).powerset, (∑ k∈T,(k:ZMod 17)⁻¹)=x := by decide +kernel
theorem small_cover17_5 : ∀ x:ZMod 17, ∃ T∈(boundedK 17 5).powerset, (∑ k∈T,(k:ZMod 17)⁻¹)=x := by decide +kernel
theorem crt_cover17 : ∀ x:ZMod 17, ∃ T∈(crtK 17).powerset, (∑ k∈T,(k:ZMod 17)⁻¹)=x := by decide +kernel
theorem small_cover19_1 : ∀ x:ZMod 19, ∃ T∈(boundedK 19 1).powerset, (∑ k∈T,(k:ZMod 19)⁻¹)=x := by decide +kernel
theorem small_cover19_2 : ∀ x:ZMod 19, ∃ T∈(boundedK 19 2).powerset, (∑ k∈T,(k:ZMod 19)⁻¹)=x := by decide +kernel
theorem small_cover19_3 : ∀ x:ZMod 19, ∃ T∈(boundedK 19 3).powerset, (∑ k∈T,(k:ZMod 19)⁻¹)=x := by decide +kernel
theorem small_cover19_4 : ∀ x:ZMod 19, ∃ T∈(boundedK 19 4).powerset, (∑ k∈T,(k:ZMod 19)⁻¹)=x := by decide +kernel
theorem small_cover19_5 : ∀ x:ZMod 19, ∃ T∈(boundedK 19 5).powerset, (∑ k∈T,(k:ZMod 19)⁻¹)=x := by decide +kernel
theorem crt_cover19 : ∀ x:ZMod 19, ∃ T∈(crtK 19).powerset, (∑ k∈T,(k:ZMod 19)⁻¹)=x := by decide +kernel
theorem small_cover23_1 : ∀ x:ZMod 23, ∃ T∈(boundedK 23 1).powerset, (∑ k∈T,(k:ZMod 23)⁻¹)=x := by decide +kernel
theorem small_cover23_2 : ∀ x:ZMod 23, ∃ T∈(boundedK 23 2).powerset, (∑ k∈T,(k:ZMod 23)⁻¹)=x := by decide +kernel
theorem small_cover23_3 : ∀ x:ZMod 23, ∃ T∈(boundedK 23 3).powerset, (∑ k∈T,(k:ZMod 23)⁻¹)=x := by decide +kernel
theorem small_cover23_4 : ∀ x:ZMod 23, ∃ T∈(boundedK 23 4).powerset, (∑ k∈T,(k:ZMod 23)⁻¹)=x := by decide +kernel
theorem small_cover23_5 : ∀ x:ZMod 23, ∃ T∈(boundedK 23 5).powerset, (∑ k∈T,(k:ZMod 23)⁻¹)=x := by decide +kernel
theorem crt_cover23 : ∀ x:ZMod 23, ∃ T∈(crtK 23).powerset, (∑ k∈T,(k:ZMod 23)⁻¹)=x := by decide +kernel
theorem bounded_small_cover (p r : ℕ) (hp:p∈evenBasePrimes) (hr:0<r) (hr4:r≤5) (x:ZMod p):
    ∃ T⊆boundedK p r,(∑ k∈T,(k:ZMod p)⁻¹)=x := by
  simp [evenBasePrimes] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> interval_cases r
  · obtain ⟨T,hT,hx⟩:=small_cover13_1 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover13_2 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover13_3 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover13_4 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover13_5 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover17_1 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover17_2 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover17_3 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover17_4 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover17_5 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover19_1 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover19_2 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover19_3 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover19_4 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover19_5 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover23_1 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover23_2 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover23_3 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover23_4 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=small_cover23_5 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
theorem crt_cover (p:ℕ) (hp:p∈evenBasePrimes) (x:ZMod p):
    ∃ T⊆crtK p,(∑ k∈T,(k:ZMod p)⁻¹)=x := by
  simp [evenBasePrimes] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · obtain ⟨T,hT,hx⟩:=crt_cover13 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=crt_cover17 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=crt_cover19 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
  · obtain ⟨T,hT,hx⟩:=crt_cover23 x
    exact ⟨T,Finset.mem_powerset.mp hT,hx⟩
theorem bandK_cover (p r:ℕ) (hp:p∈evenBasePrimes) (hr:0<r) (x:ZMod p):
    ∃ T⊆bandK p r,(∑ k∈T,(k:ZMod p)⁻¹)=x := by
  by_cases h:r≤5
  · simpa [bandK,h] using bounded_small_cover p r hp hr h x
  obtain ⟨T,hT,hx⟩:=crt_cover p hp x
  refine ⟨T.image (fun k=>k+shiftK p r),by simpa [bandK,h] using Finset.image_subset_image (f:=fun k=>k+shiftK p r) hT,?_⟩
  rw [Finset.sum_image (fun a ha b hb hab=>by omega)]
  have hs:(shiftK p r:ZMod p)=0:=(ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_of_dvd_left (modulus_dvd p hp) _)
  simpa [Nat.cast_add,hs] using hx

#print axioms bandK_cover
end Erdos287.FreeLayerLift
