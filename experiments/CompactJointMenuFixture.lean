import CompactJointMenus
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def rows3 : Finset ℕ := {13,17,19}
def menu3 (p:ℕ) : Finset ℕ :=
  if p=13 then {351,364,429,559}
  else if p=17 then {425,714,799,1071,1343}
  else {475,532,855,1026,1121}
def pool3 : Finset ℕ := rows3.biUnion menu3
theorem pool3_card : pool3.card=14 := by decide +kernel
theorem pool3_sep : ∀ d∈pool3,d+1∉pool3 := by decide +kernel
theorem pool3_inside : ∀ d∈pool3,350<d∧d<1600 := by decide +kernel
theorem menu3_dis : ∀ i∈rows3,∀ j∈rows3,i≠j→Disjoint (menu3 i) (menu3 j) := by decide +kernel
theorem menu3_coprime : ∀ i∈rows3,∀ j∈rows3,i≠j→∀ d∈menu3 j,Nat.Coprime (i^2) d := by decide +kernel
theorem menu3_lcm : ∀ i∈rows3,i^2∣exampleD := by
  intro i hi
  simp [rows3] at hi
  rcases hi with rfl|rfl|rfl
  · exact (show 13^2∣507 by decide).trans (Finset.dvd_lcm (show 507∈Finset.Icc 350 1600 from by decide))
  · exact (show 17^2∣578 by decide).trans (Finset.dvd_lcm (show 578∈Finset.Icc 350 1600 from by decide))
  · exact (show 19^2∣361 by decide).trans (Finset.dvd_lcm (show 361∈Finset.Icc 350 1600 from by decide))
theorem menu3_cross : ∀ i∈rows3,∀ j∈rows3,i≠j→∀ d∈menu3 j,(i:ℤ)^2∣((exampleD/d:ℕ):ℤ) := by
  intro i hi j hj hij d hd
  have hcop:=menu3_coprime i hi j hj hij d hd
  have hI:=pool3_inside d (Finset.mem_biUnion.mpr ⟨j,hj,hd⟩)
  have hdiv:d∣exampleD:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hI.1.le,hI.2.le⟩)
  have he:exampleD=d*(exampleD/d):=(Nat.mul_div_cancel' hdiv).symm
  have hm:=menu3_lcm i hi
  rw [he] at hm
  exact_mod_cast hcop.dvd_of_dvd_mul_left hm

def menu3Weight (p d:ℕ) : ℤ :=
  if p=13 then (if d=351 then 65 else if d=364 then 117 else if d=429 then 130 else 143)
  else if p=17 then (if d=425 then 85 else if d=714 then 85 else if d=799 then 119 else if d=1071 then 153 else 272)
  else (if d=475 then 323 else if d=532 then 95 else if d=855 then 19 else if d=1026 then 76 else 247)

theorem menu3_residue13 : ∀ r:Fin 13,∃ T∈(menu3 13).powerset,(∑ d∈T,menu3Weight 13 d)%169=13*(r.val:ℤ) := by decide +kernel
theorem menu3_residue17 : ∀ r:Fin 17,∃ T∈(menu3 17).powerset,(∑ d∈T,menu3Weight 17 d)%289=17*(r.val:ℤ) := by decide +kernel
theorem menu3_residue19 : ∀ r:Fin 19,∃ T∈(menu3 19).powerset,(∑ d∈T,menu3Weight 19 d)%361=19*(r.val:ℤ) := by decide +kernel
theorem menu3_weight13 : ∀ d∈menu3 13,(exampleD/d)%169=(menu3Weight 13 d).toNat := by
  intro d hd
  simp [menu3] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide +kernel
theorem menu3_weight17 : ∀ d∈menu3 17,(exampleD/d)%289=(menu3Weight 17 d).toNat := by
  intro d hd
  simp [menu3] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem menu3_weight19 : ∀ d∈menu3 19,(exampleD/d)%361=(menu3Weight 19 d).toNat := by
  intro d hd
  simp [menu3] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem menu3_weight (p:ℕ) (hp:p∈rows3) (d:ℕ) (hd:d∈menu3 p) :
    ((exampleD/d:ℕ):ℤ)%(p:ℤ)^2=menu3Weight p d := by
  have h0:∀ p∈rows3,∀ d∈menu3 p,0≤menu3Weight p d:=by decide +kernel
  simp [rows3] at hp
  rcases hp with rfl|rfl|rfl
  · have hh:=menu3_weight13 d hd
    change ((exampleD/d:ℕ):ℤ)%169=_
    have h:=h0 13 (by decide) d hd
    have hc:((exampleD/d%169:ℕ):ℤ)=((menu3Weight 13 d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) hh
    rw [Int.toNat_of_nonneg h] at hc
    exact_mod_cast hc
  · have hh:=menu3_weight17 d hd
    change ((exampleD/d:ℕ):ℤ)%289=_
    have h:=h0 17 (by decide) d hd
    have hc:((exampleD/d%289:ℕ):ℤ)=((menu3Weight 17 d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) hh
    rw [Int.toNat_of_nonneg h] at hc
    exact_mod_cast hc
  · have hh:=menu3_weight19 d hd
    change ((exampleD/d:ℕ):ℤ)%361=_
    have h:=h0 19 (by decide) d hd
    have hc:((exampleD/d%361:ℕ):ℤ)=((menu3Weight 19 d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) hh
    rw [Int.toNat_of_nonneg h] at hc
    exact_mod_cast hc
theorem menu3_sum (p:ℕ) (hp:p∈rows3) (T:Finset ℕ) (hT:T⊆menu3 p) :
    (∑ d∈T,((exampleD/d:ℕ):ℤ))%(p:ℤ)^2=(∑ d∈T,menu3Weight p d)%(p:ℤ)^2 := by
  induction T using Finset.induction_on with
  | empty=>simp
  | @insert d T hd ih =>
    rw [Finset.sum_insert hd,Finset.sum_insert hd,Int.add_emod,Int.add_emod (menu3Weight p d),
      menu3_weight p hp d (hT (Finset.mem_insert_self _ _)),ih (fun n hn=>hT (Finset.mem_insert_of_mem hn))]
    have hpos:∀ p∈rows3,∀ d∈menu3 p,0≤menu3Weight p d∧menu3Weight p d<(p:ℤ)^2:=by decide +kernel
    rw [Int.emod_eq_of_lt (hpos p hp d (hT (Finset.mem_insert_self _ _))).1 (hpos p hp d (hT (Finset.mem_insert_self _ _))).2]

theorem menu3_actual (p:ℕ) (hp:p∈rows3) (N:ℤ) (hN:(p:ℤ)∣N) :
    ∃ T⊆menu3 p,(p:ℤ)^2∣N+∑ d∈T,((exampleD/d:ℕ):ℤ) := by
  obtain ⟨x,rfl⟩:=hN
  have hres:=fun T (hT:T⊆menu3 p)=>menu3_sum p hp T hT
  simp [rows3] at hp
  rcases hp with rfl|rfl|rfl
  · let r:Fin 13:=⟨((-x)%13).toNat,by omega⟩
    obtain ⟨T,hT,hr⟩:=menu3_residue13 r
    have hs:=Finset.mem_powerset.mp hT
    refine ⟨T,hs,?_⟩
    have he:(r.val:ℤ)=(-x)%13:=by dsimp [r];omega
    have hh:=hres T hs
    change (∑ d∈T,((exampleD/d:ℕ):ℤ))%169=(∑ d∈T,menu3Weight 13 d)%169 at hh
    rw [hr,he] at hh
    change (169:ℤ)∣_
    omega
  · let r:Fin 17:=⟨((-x)%17).toNat,by omega⟩
    obtain ⟨T,hT,hr⟩:=menu3_residue17 r
    have hs:=Finset.mem_powerset.mp hT
    refine ⟨T,hs,?_⟩
    have he:(r.val:ℤ)=(-x)%17:=by dsimp [r];omega
    have hh:=hres T hs
    change (∑ d∈T,((exampleD/d:ℕ):ℤ))%289=(∑ d∈T,menu3Weight 17 d)%289 at hh
    rw [hr,he] at hh
    change (289:ℤ)∣_
    omega
  · let r:Fin 19:=⟨((-x)%19).toNat,by omega⟩
    obtain ⟨T,hT,hr⟩:=menu3_residue19 r
    have hs:=Finset.mem_powerset.mp hT
    refine ⟨T,hs,?_⟩
    have he:(r.val:ℤ)=(-x)%19:=by dsimp [r];omega
    have hh:=hres T hs
    change (∑ d∈T,((exampleD/d:ℕ):ℤ))%361=(∑ d∈T,menu3Weight 19 d)%361 at hh
    rw [hr,he] at hh
    change (361:ℤ)∣_
    omega

theorem three_row_repair (S:Finset ℕ)
    (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600)
    (hprot:∀ d∈pool3,d-1∈S∧d+1∈S)
    (hN:∀ p∈rows3,(p:ℤ)∣∑ d∈S\pool3,((exampleD/d:ℕ):ℤ)) :
    ∃ T⊆pool3,compactGapSafe ((S\pool3)∪T) 350 1600 ∧
      ∀ p∈rows3,(p:ℤ)^2∣∑ d∈(S\pool3)∪T,((exampleD/d:ℕ):ℤ) := by
  apply joint_menu_gap_lift S rows3 menu3 350 1600 _ (fun p=>(p:ℤ)^2) hS hg _ pool3_sep menu3_dis menu3_cross
  · intro i hi
    exact menu3_actual i hi _ (hN i hi)
  · intro d hd
    exact ⟨(pool3_inside d hd).1,(pool3_inside d hd).2,hprot d hd⟩
#print axioms three_row_repair
end Erdos287.FreeLayerLift
