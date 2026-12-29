import CompactCofactorActualLift
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def fourRowPrimes : Finset ℕ := {23,29,31,37}
def fourRowLayer (p i:ℕ) : Finset ℕ :=
  if p=37 then (if i=0 then {1369,2738,4107,5476,8214,10952} else {3774,3885,3922,4477,7030,7363,8769}) else
  if p=31 then (if i=0 then {2883,4805,5766,6727,10571,11532} else {3007,4092,4371,5828,7471,9796}) else
  if p=29 then (if i=0 then {4205,5046,5887,7569,8410,10092,10933} else {2987,3132,3915,5597,6612,7163}) else
  if i=0 then {3174,4761,6877,7406,8464,10051,11109} else {3312,4646,4922,8165,8257,10465,10902}
def fourRowCofactor (p i d:ℕ) : ℕ := d/p^(2-i)
def fourRowMenu (p:ℕ) : Finset ℕ := (Finset.range 2).biUnion (fourRowLayer p)
def fourRowPool : Finset ℕ := fourRowPrimes.biUnion fourRowMenu
theorem fourRowPool_card : fourRowPool.card=52 := by decide +kernel
theorem fourRowPool_sep : ∀ d∈fourRowPool,d+1∉fourRowPool := by decide +kernel
theorem fourRowPool_inside : ∀ d∈fourRowPool,1200<d∧d<12000 := by decide +kernel
theorem fourRowP : ∀ p∈fourRowPrimes,p.Prime := by decide +kernel
theorem fourRowCross : ∀ p∈fourRowPrimes,∀ q∈fourRowPrimes,p≠q→∀ d∈fourRowMenu q,Nat.Coprime (p^2) d := by decide +kernel
theorem fourRowDis : ∀ p∈fourRowPrimes,∀ q∈fourRowPrimes,p≠q→Disjoint (fourRowMenu p) (fourRowMenu q) := by decide +kernel
theorem fourRowFactors : ∀ p∈fourRowPrimes,∀ i∈Finset.range 2,∀ d∈fourRowLayer p i,
    0<d∧d=p^(2-i)*fourRowCofactor p i d∧(fourRowCofactor p i d)%p≠0 := by decide +kernel
theorem cof37_0 : ∀ r:ZMod 37,∃ T∈(fourRowLayer 37 0).powerset,
    (∑ d∈T,(fourRowCofactor 37 0 d:ZMod 37)⁻¹)=r := by decide +kernel
theorem cof37_1 : ∀ r:ZMod 37,∃ T∈(fourRowLayer 37 1).powerset,
    (∑ d∈T,(fourRowCofactor 37 1 d:ZMod 37)⁻¹)=r := by decide +kernel
theorem cof31_0 : ∀ r:ZMod 31,∃ T∈(fourRowLayer 31 0).powerset,
    (∑ d∈T,(fourRowCofactor 31 0 d:ZMod 31)⁻¹)=r := by decide +kernel
theorem cof31_1 : ∀ r:ZMod 31,∃ T∈(fourRowLayer 31 1).powerset,
    (∑ d∈T,(fourRowCofactor 31 1 d:ZMod 31)⁻¹)=r := by decide +kernel
theorem cof29_0 : ∀ r:ZMod 29,∃ T∈(fourRowLayer 29 0).powerset,
    (∑ d∈T,(fourRowCofactor 29 0 d:ZMod 29)⁻¹)=r := by decide +kernel
theorem cof29_1 : ∀ r:ZMod 29,∃ T∈(fourRowLayer 29 1).powerset,
    (∑ d∈T,(fourRowCofactor 29 1 d:ZMod 29)⁻¹)=r := by decide +kernel
theorem cof23_0 : ∀ r:ZMod 23,∃ T∈(fourRowLayer 23 0).powerset,
    (∑ d∈T,(fourRowCofactor 23 0 d:ZMod 23)⁻¹)=r := by decide +kernel
theorem cof23_1 : ∀ r:ZMod 23,∃ T∈(fourRowLayer 23 1).powerset,
    (∑ d∈T,(fourRowCofactor 23 1 d:ZMod 23)⁻¹)=r := by decide +kernel
theorem fourRowMenuCover (p:ℕ) (hp:p∈fourRowPrimes) (i:ℕ) (hi:i<2) :
    ∀ r:ZMod p,∃ T⊆fourRowLayer p i,(∑ d∈T,(fourRowCofactor p i d:ZMod p)⁻¹)=r := by
  intro r
  have hh:i=0∨i=1:=by omega
  simp [fourRowPrimes] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> rcases hh with rfl|rfl
  · obtain ⟨T,hT,hr⟩:=cof23_0 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=cof23_1 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=cof29_0 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=cof29_1 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=cof31_0 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=cof31_1 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=cof37_0 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=cof37_1 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
def fourRowD : ℕ := (Finset.Icc 1200 12000).lcm id
theorem fourRowD_pos:0<fourRowD:=by
  unfold fourRowD
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro d hd
  change d≠0
  have h:=Finset.mem_Icc.mp hd
  omega
theorem fourRowD_val (p:ℕ) (hp:p∈fourRowPrimes):fourRowD.factorization p=2:=by
  have hp':p.Prime:=fourRowP p hp
  have hsq:p^2∣fourRowD:=by
    have hsite:∀ p∈fourRowPrimes,∃ d∈Finset.Icc 1200 12000,p^2∣d:=by
      intro p hp
      simp [fourRowPrimes] at hp
      rcases hp with rfl|rfl|rfl|rfl
      · exact ⟨1587,Finset.mem_Icc.mpr (by omega),by decide⟩
      · exact ⟨1682,Finset.mem_Icc.mpr (by omega),by decide⟩
      · exact ⟨1922,Finset.mem_Icc.mpr (by omega),by decide⟩
      · exact ⟨1369,Finset.mem_Icc.mpr (by omega),by decide⟩
    obtain ⟨d,hd,hdiv⟩:=hsite p hp
    exact hdiv.trans (Finset.dvd_lcm hd)
  have hlo:2≤fourRowD.factorization p:=(hp'.pow_dvd_iff_le_factorization fourRowD_pos.ne').mp hsq
  have hhi:¬3≤fourRowD.factorization p:=by
    intro hh
    have hpow:p^3∣fourRowD:=(hp'.pow_dvd_iff_le_factorization fourRowD_pos.ne').mpr hh
    obtain ⟨d,hd,hdiv⟩:=Erdos287.CompactPole.prime_power_lcm_carrier (Finset.Icc 1200 12000) p 3
      hp' (by decide) (fun d hd=>by have :=Finset.mem_Icc.mp hd;omega) hpow
    have hle:=Nat.le_of_dvd (by have :=Finset.mem_Icc.mp hd;omega) hdiv
    have hd2: d≤12000:=(Finset.mem_Icc.mp hd).2
    simp [fourRowPrimes] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num at hle <;> omega
  omega
theorem fourRowActual (p:ℕ) (hp:p∈fourRowPrimes) (N:ℤ):
  ∃ T⊆fourRowMenu p,(p:ℤ)^2∣N+∑ d∈T,((fourRowD/d:ℕ):ℤ) := by
  apply complete_cofactor_lift fourRowD p 2 (fourRowP p hp) fourRowD_pos (fourRowD_val p hp)
    (fourRowLayer p) (fourRowCofactor p) N
  · intro i hi d hd
    have h:=fourRowFactors p hp i (Finset.mem_range.mpr hi) d hd
    have hi': d∈fourRowPool:=Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,hd⟩⟩
    have hh:=fourRowPool_inside d hi'
    refine ⟨h.1,Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hh.1.le,hh.2.le⟩),h.2.1,?_⟩
    intro hz
    exact h.2.2 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  · exact fourRowMenuCover p hp
theorem fourRowFull (S:Finset ℕ)
    (hS:S⊆Finset.Icc 1200 12000) (hg:compactGapSafe S 1200 12000)
    (hprot:∀ d∈fourRowPool,d-1∈S∧d+1∈S):
    ∃ T⊆fourRowPool,compactGapSafe ((S\fourRowPool)∪T) 1200 12000 ∧
      ∀ p∈fourRowPrimes,(p:ℤ)^2∣∑ d∈(S\fourRowPool)∪T,((fourRowD/d:ℕ):ℤ) := by
  apply joint_menu_gap_lift S fourRowPrimes fourRowMenu 1200 12000 _ (fun p=>(p:ℤ)^2) hS hg _ fourRowPool_sep fourRowDis _
  · intro i hi
    exact fourRowActual i hi _
  · intro d hd
    exact ⟨(fourRowPool_inside d hd).1,(fourRowPool_inside d hd).2,hprot d hd⟩
  · intro p hp q hq hn d hd
    have hcop:=fourRowCross p hp q hq hn d hd
    have hi:=fourRowPool_inside d (Finset.mem_biUnion.mpr ⟨q,hq,hd⟩)
    have hdiv:d∣fourRowD:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hi.1.le,hi.2.le⟩)
    have he:fourRowD=d*(fourRowD/d):=(Nat.mul_div_cancel' hdiv).symm
    have hm:p^2∣fourRowD:=((fourRowP p hp).pow_dvd_iff_le_factorization fourRowD_pos.ne').mpr (by rw [fourRowD_val p hp])
    rw [he] at hm
    exact_mod_cast hcop.dvd_of_dvd_mul_left hm
#print axioms fourRowFull
end Erdos287.FreeLayerLift
