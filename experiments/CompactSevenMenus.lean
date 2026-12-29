import CompactJointMenus
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rows7 : Finset ℕ := {13,17,19,23,29,31,37}
def menu7 (p:ℕ) : Finset ℕ :=
  if p=13 then {351,364,429,559}
  else if p=17 then {425,714,799,1071,1343}
  else if p=19 then {475,532,855,1026,1121}
  else if p=23 then {414,506,575,736,805}
  else if p=29 then {435,638,783,870,1160}
  else if p=31 then {496,775,868,1023,1240,1271,1364}
  else {370,407,666,1036,1184,1221,1332}
def pool7 : Finset ℕ := rows7.biUnion menu7
theorem pool7_card : pool7.card=38 := by decide +kernel
theorem pool7_sep : ∀ d∈pool7,d+1∉pool7 := by decide +kernel
theorem pool7_inside : ∀ d∈pool7,350<d∧d<1600 := by decide +kernel
theorem menu7_dis : ∀ i∈rows7,∀ j∈rows7,i≠j→Disjoint (menu7 i) (menu7 j) := by decide +kernel
theorem menu7_coprime : ∀ i∈rows7,∀ j∈rows7,i≠j→∀ d∈menu7 j,Nat.Coprime (i^2) d := by decide +kernel
theorem menu7_lcm : ∀ i∈rows7,i^2∣exampleD := by
  intro i hi
  simp [rows7] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (show 13^2∣507 by decide).trans (Finset.dvd_lcm (show 507∈Finset.Icc 350 1600 from by decide))
  · exact (show 17^2∣578 by decide).trans (Finset.dvd_lcm (show 578∈Finset.Icc 350 1600 from by decide))
  · exact (show 19^2∣361 by decide).trans (Finset.dvd_lcm (show 361∈Finset.Icc 350 1600 from by decide))
  · exact (show 23^2∣529 by decide).trans (Finset.dvd_lcm (show 529∈Finset.Icc 350 1600 from by decide))
  · exact (show 29^2∣841 by decide).trans (Finset.dvd_lcm (show 841∈Finset.Icc 350 1600 from by decide))
  · exact (show 31^2∣961 by decide).trans (Finset.dvd_lcm (show 961∈Finset.Icc 350 1600 from by decide))
  · exact (show 37^2∣1369 by decide).trans (Finset.dvd_lcm (show 1369∈Finset.Icc 350 1600 from by decide))
theorem menu7_cross : ∀ i∈rows7,∀ j∈rows7,i≠j→∀ d∈menu7 j,(i:ℤ)^2∣((exampleD/d:ℕ):ℤ) := by
  intro i hi j hj hij d hd
  have hcop:=menu7_coprime i hi j hj hij d hd
  have hI:=pool7_inside d (Finset.mem_biUnion.mpr ⟨j,hj,hd⟩)
  have hdiv:d∣exampleD:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hI.1.le,hI.2.le⟩)
  have he:exampleD=d*(exampleD/d):=(Nat.mul_div_cancel' hdiv).symm
  have hm:=menu7_lcm i hi
  rw [he] at hm
  exact_mod_cast hcop.dvd_of_dvd_mul_left hm

def menu7Weight (p d:ℕ) : ℤ :=
  if p=13 then (if d=351 then 65 else if d=364 then 117 else if d=429 then 130 else 143)
  else if p=17 then (if d=425 then 85 else if d=714 then 85 else if d=799 then 119 else if d=1071 then 153 else 272)
  else if p=19 then (if d=475 then 323 else if d=532 then 95 else if d=855 then 19 else if d=1026 then 76 else 247)
  else if p=23 then (if d=414 then 506 else if d=506 then 414 else if d=575 then 322 else if d=736 then 483 else 230)
  else if p=29 then (if d=435 then 754 else if d=638 then 667 else if d=783 then 232 else if d=870 then 377 else 493)
  else if p=31 then (if d=496 then 62 else if d=775 then 155 else if d=868 then 310 else if d=1023 then 496 else if d=1240 then 217 else if d=1271 then 868 else 372)
  else (if d=370 then 407 else if d=407 then 370 else if d=666 then 74 else if d=1036 then 1221 else if d=1184 then 555 else if d=1221 then 1036 else 37)
theorem menu7_residue13 : ∀ r:Fin 13,∃ T∈(menu7 13).powerset,(∑ d∈T,menu7Weight 13 d)%169=13*(r.val:ℤ) := by decide +kernel
theorem menu7_weight13 : ∀ d∈menu7 13,(exampleD/d)%169=(menu7Weight 13 d).toNat := by
  intro d hd
  simp [menu7] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide +kernel
theorem menu7_residue17 : ∀ r:Fin 17,∃ T∈(menu7 17).powerset,(∑ d∈T,menu7Weight 17 d)%289=17*(r.val:ℤ) := by decide +kernel
theorem menu7_weight17 : ∀ d∈menu7 17,(exampleD/d)%289=(menu7Weight 17 d).toNat := by
  intro d hd
  simp [menu7] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem menu7_residue19 : ∀ r:Fin 19,∃ T∈(menu7 19).powerset,(∑ d∈T,menu7Weight 19 d)%361=19*(r.val:ℤ) := by decide +kernel
theorem menu7_weight19 : ∀ d∈menu7 19,(exampleD/d)%361=(menu7Weight 19 d).toNat := by
  intro d hd
  simp [menu7] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem menu7_residue23 : ∀ r:Fin 23,∃ T∈(menu7 23).powerset,(∑ d∈T,menu7Weight 23 d)%529=23*(r.val:ℤ) := by decide +kernel
theorem menu7_weight23 : ∀ d∈menu7 23,(exampleD/d)%529=(menu7Weight 23 d).toNat := by
  intro d hd
  simp [menu7] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem menu7_residue29 : ∀ r:Fin 29,∃ T∈(menu7 29).powerset,(∑ d∈T,menu7Weight 29 d)%841=29*(r.val:ℤ) := by decide +kernel
theorem menu7_weight29 : ∀ d∈menu7 29,(exampleD/d)%841=(menu7Weight 29 d).toNat := by
  intro d hd
  simp [menu7] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem menu7_residue31 : ∀ r:Fin 31,∃ T∈(menu7 31).powerset,(∑ d∈T,menu7Weight 31 d)%961=31*(r.val:ℤ) := by decide +kernel
theorem menu7_weight31 : ∀ d∈menu7 31,(exampleD/d)%961=(menu7Weight 31 d).toNat := by
  intro d hd
  simp [menu7] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem menu7_residue37 : ∀ r:Fin 37,∃ T∈(menu7 37).powerset,(∑ d∈T,menu7Weight 37 d)%1369=37*(r.val:ℤ) := by decide +kernel
theorem menu7_weight37 : ∀ d∈menu7 37,(exampleD/d)%1369=(menu7Weight 37 d).toNat := by
  intro d hd
  simp [menu7] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem menu7_weight (p:ℕ) (hp:p∈rows7) (d:ℕ) (hd:d∈menu7 p) :
    ((exampleD/d:ℕ):ℤ)%(p:ℤ)^2=menu7Weight p d := by
  have h0:∀ p∈rows7,∀ d∈menu7 p,0≤menu7Weight p d:=by decide +kernel
  simp [rows7] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hh:=menu7_weight13 d hd
    change ((exampleD/d:ℕ):ℤ)%169=_
    have h:=h0 13 (by decide) d hd
    have hc:((exampleD/d%169:ℕ):ℤ)=((menu7Weight 13 d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) hh
    rw [Int.toNat_of_nonneg h] at hc
    exact_mod_cast hc
  · have hh:=menu7_weight17 d hd
    change ((exampleD/d:ℕ):ℤ)%289=_
    have h:=h0 17 (by decide) d hd
    have hc:((exampleD/d%289:ℕ):ℤ)=((menu7Weight 17 d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) hh
    rw [Int.toNat_of_nonneg h] at hc
    exact_mod_cast hc
  · have hh:=menu7_weight19 d hd
    change ((exampleD/d:ℕ):ℤ)%361=_
    have h:=h0 19 (by decide) d hd
    have hc:((exampleD/d%361:ℕ):ℤ)=((menu7Weight 19 d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) hh
    rw [Int.toNat_of_nonneg h] at hc
    exact_mod_cast hc
  · have hh:=menu7_weight23 d hd
    change ((exampleD/d:ℕ):ℤ)%529=_
    have h:=h0 23 (by decide) d hd
    have hc:((exampleD/d%529:ℕ):ℤ)=((menu7Weight 23 d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) hh
    rw [Int.toNat_of_nonneg h] at hc
    exact_mod_cast hc
  · have hh:=menu7_weight29 d hd
    change ((exampleD/d:ℕ):ℤ)%841=_
    have h:=h0 29 (by decide) d hd
    have hc:((exampleD/d%841:ℕ):ℤ)=((menu7Weight 29 d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) hh
    rw [Int.toNat_of_nonneg h] at hc
    exact_mod_cast hc
  · have hh:=menu7_weight31 d hd
    change ((exampleD/d:ℕ):ℤ)%961=_
    have h:=h0 31 (by decide) d hd
    have hc:((exampleD/d%961:ℕ):ℤ)=((menu7Weight 31 d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) hh
    rw [Int.toNat_of_nonneg h] at hc
    exact_mod_cast hc
  · have hh:=menu7_weight37 d hd
    change ((exampleD/d:ℕ):ℤ)%1369=_
    have h:=h0 37 (by decide) d hd
    have hc:((exampleD/d%1369:ℕ):ℤ)=((menu7Weight 37 d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) hh
    rw [Int.toNat_of_nonneg h] at hc
    exact_mod_cast hc
theorem menu7_sum (p:ℕ) (hp:p∈rows7) (T:Finset ℕ) (hT:T⊆menu7 p) :
    (∑ d∈T,((exampleD/d:ℕ):ℤ))%(p:ℤ)^2=(∑ d∈T,menu7Weight p d)%(p:ℤ)^2 := by
  induction T using Finset.induction_on with
  | empty=>simp
  | @insert d T hd ih =>
    rw [Finset.sum_insert hd,Finset.sum_insert hd,Int.add_emod,Int.add_emod (menu7Weight p d),
      menu7_weight p hp d (hT (Finset.mem_insert_self _ _)),ih (fun n hn=>hT (Finset.mem_insert_of_mem hn))]
    have hpos:∀ p∈rows7,∀ d∈menu7 p,0≤menu7Weight p d∧menu7Weight p d<(p:ℤ)^2:=by decide +kernel
    rw [Int.emod_eq_of_lt (hpos p hp d (hT (Finset.mem_insert_self _ _))).1 (hpos p hp d (hT (Finset.mem_insert_self _ _))).2]

theorem menu7_actual (p:ℕ) (hp:p∈rows7) (N:ℤ) (hN:(p:ℤ)∣N) :
    ∃ T⊆menu7 p,(p:ℤ)^2∣N+∑ d∈T,((exampleD/d:ℕ):ℤ) := by
  obtain ⟨x,rfl⟩:=hN
  have hres:=fun T (hT:T⊆menu7 p)=>menu7_sum p hp T hT
  simp [rows7] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · let r:Fin 13:=⟨((-x)%13).toNat,by omega⟩
    obtain ⟨T,hT,hr⟩:=menu7_residue13 r
    have hs:=Finset.mem_powerset.mp hT
    refine ⟨T,hs,?_⟩
    have he:(r.val:ℤ)=(-x)%13:=by dsimp [r];omega
    have hh:=hres T hs
    change (∑ d∈T,((exampleD/d:ℕ):ℤ))%169=(∑ d∈T,menu7Weight 13 d)%169 at hh
    rw [hr,he] at hh
    change (169:ℤ)∣_
    omega
  · let r:Fin 17:=⟨((-x)%17).toNat,by omega⟩
    obtain ⟨T,hT,hr⟩:=menu7_residue17 r
    have hs:=Finset.mem_powerset.mp hT
    refine ⟨T,hs,?_⟩
    have he:(r.val:ℤ)=(-x)%17:=by dsimp [r];omega
    have hh:=hres T hs
    change (∑ d∈T,((exampleD/d:ℕ):ℤ))%289=(∑ d∈T,menu7Weight 17 d)%289 at hh
    rw [hr,he] at hh
    change (289:ℤ)∣_
    omega
  · let r:Fin 19:=⟨((-x)%19).toNat,by omega⟩
    obtain ⟨T,hT,hr⟩:=menu7_residue19 r
    have hs:=Finset.mem_powerset.mp hT
    refine ⟨T,hs,?_⟩
    have he:(r.val:ℤ)=(-x)%19:=by dsimp [r];omega
    have hh:=hres T hs
    change (∑ d∈T,((exampleD/d:ℕ):ℤ))%361=(∑ d∈T,menu7Weight 19 d)%361 at hh
    rw [hr,he] at hh
    change (361:ℤ)∣_
    omega
  · let r:Fin 23:=⟨((-x)%23).toNat,by omega⟩
    obtain ⟨T,hT,hr⟩:=menu7_residue23 r
    have hs:=Finset.mem_powerset.mp hT
    refine ⟨T,hs,?_⟩
    have he:(r.val:ℤ)=(-x)%23:=by dsimp [r];omega
    have hh:=hres T hs
    change (∑ d∈T,((exampleD/d:ℕ):ℤ))%529=(∑ d∈T,menu7Weight 23 d)%529 at hh
    rw [hr,he] at hh
    change (529:ℤ)∣_
    omega
  · let r:Fin 29:=⟨((-x)%29).toNat,by omega⟩
    obtain ⟨T,hT,hr⟩:=menu7_residue29 r
    have hs:=Finset.mem_powerset.mp hT
    refine ⟨T,hs,?_⟩
    have he:(r.val:ℤ)=(-x)%29:=by dsimp [r];omega
    have hh:=hres T hs
    change (∑ d∈T,((exampleD/d:ℕ):ℤ))%841=(∑ d∈T,menu7Weight 29 d)%841 at hh
    rw [hr,he] at hh
    change (841:ℤ)∣_
    omega
  · let r:Fin 31:=⟨((-x)%31).toNat,by omega⟩
    obtain ⟨T,hT,hr⟩:=menu7_residue31 r
    have hs:=Finset.mem_powerset.mp hT
    refine ⟨T,hs,?_⟩
    have he:(r.val:ℤ)=(-x)%31:=by dsimp [r];omega
    have hh:=hres T hs
    change (∑ d∈T,((exampleD/d:ℕ):ℤ))%961=(∑ d∈T,menu7Weight 31 d)%961 at hh
    rw [hr,he] at hh
    change (961:ℤ)∣_
    omega
  · let r:Fin 37:=⟨((-x)%37).toNat,by omega⟩
    obtain ⟨T,hT,hr⟩:=menu7_residue37 r
    have hs:=Finset.mem_powerset.mp hT
    refine ⟨T,hs,?_⟩
    have he:(r.val:ℤ)=(-x)%37:=by dsimp [r];omega
    have hh:=hres T hs
    change (∑ d∈T,((exampleD/d:ℕ):ℤ))%1369=(∑ d∈T,menu7Weight 37 d)%1369 at hh
    rw [hr,he] at hh
    change (1369:ℤ)∣_
    omega

theorem seven_row_repair (S:Finset ℕ)
    (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600)
    (hprot:∀ d∈pool7,d-1∈S∧d+1∈S)
    (hN:∀ p∈rows7,(p:ℤ)∣∑ d∈S\pool7,((exampleD/d:ℕ):ℤ)) :
    ∃ T⊆pool7,compactGapSafe ((S\pool7)∪T) 350 1600 ∧
      ∀ p∈rows7,(p:ℤ)^2∣∑ d∈(S\pool7)∪T,((exampleD/d:ℕ):ℤ) := by
  apply joint_menu_gap_lift S rows7 menu7 350 1600 _ (fun p=>(p:ℤ)^2) hS hg _ pool7_sep menu7_dis menu7_cross
  · intro i hi
    exact menu7_actual i hi _ (hN i hi)
  · intro d hd
    exact ⟨(pool7_inside d hd).1,(pool7_inside d hd).2,hprot d hd⟩
#print axioms seven_row_repair
end Erdos287.FreeLayerLift
