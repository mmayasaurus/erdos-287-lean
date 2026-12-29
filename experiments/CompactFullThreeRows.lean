import CompactJointMenus
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def widerD : ℕ := (Finset.Icc 350 2190).lcm id
def widerRows : Finset ℕ := {13,17,19}
def wider13U : Finset ℕ := {676,1352,1521,1859,2028}
def wider13UW (d:ℕ) : ℤ := if d=676 then 112 else if d=1352 then 56 else if d=1521 then 31 else if d=1859 then 10 else 150
theorem wider13U_res : ∀ r:Fin 13,∃ T∈wider13U.powerset,(∑ d∈T,wider13UW d)%13=1*(r.val:ℤ) := by decide +kernel
theorem wider13U_nat : ∀ d∈wider13U,(widerD/d)%169=(wider13UW d).toNat := by
  intro d hd
  simp [wider13U] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem wider13U_weight (d:ℕ) (hd:d∈wider13U) :
    ((widerD/d:ℕ):ℤ)%169=wider13UW d := by
  have h:∀ d∈wider13U,0≤wider13UW d:=by decide +kernel
  have hc:((widerD/d%169:ℕ):ℤ)=((wider13UW d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) (wider13U_nat d hd)
  rw [Int.toNat_of_nonneg (h d hd)] at hc
  exact_mod_cast hc
theorem wider13U_sum (T:Finset ℕ) (hT:T⊆wider13U):
    (∑ d∈T,((widerD/d:ℕ):ℤ))%169=(∑ d∈T,wider13UW d)%169 := by
  induction T using Finset.induction_on with
  | empty=>simp
  | @insert d T hd ih =>
    rw [Finset.sum_insert hd,Finset.sum_insert hd,Int.add_emod,Int.add_emod (wider13UW d),
      wider13U_weight d (hT (Finset.mem_insert_self _ _)),ih (fun n hn=>hT (Finset.mem_insert_of_mem hn))]
    have hpos:∀ d∈wider13U,0≤wider13UW d∧wider13UW d<169:=by decide +kernel
    rw [Int.emod_eq_of_lt (hpos d (hT (Finset.mem_insert_self _ _))).1 (hpos d (hT (Finset.mem_insert_self _ _))).2]
def wider13L : Finset ℕ := {637,1456,1638,1833,1950}
def wider13LW (d:ℕ) : ℤ := if d=637 then 143 else if d=1456 then 52 else if d=1638 then 65 else if d=1833 then 130 else 156
theorem wider13L_res : ∀ r:Fin 13,∃ T∈wider13L.powerset,(∑ d∈T,wider13LW d)%169=13*(r.val:ℤ) := by decide +kernel
theorem wider13L_nat : ∀ d∈wider13L,(widerD/d)%169=(wider13LW d).toNat := by
  intro d hd
  simp [wider13L] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem wider13L_weight (d:ℕ) (hd:d∈wider13L) :
    ((widerD/d:ℕ):ℤ)%169=wider13LW d := by
  have h:∀ d∈wider13L,0≤wider13LW d:=by decide +kernel
  have hc:((widerD/d%169:ℕ):ℤ)=((wider13LW d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) (wider13L_nat d hd)
  rw [Int.toNat_of_nonneg (h d hd)] at hc
  exact_mod_cast hc
theorem wider13L_sum (T:Finset ℕ) (hT:T⊆wider13L):
    (∑ d∈T,((widerD/d:ℕ):ℤ))%169=(∑ d∈T,wider13LW d)%169 := by
  induction T using Finset.induction_on with
  | empty=>simp
  | @insert d T hd ih =>
    rw [Finset.sum_insert hd,Finset.sum_insert hd,Int.add_emod,Int.add_emod (wider13LW d),
      wider13L_weight d (hT (Finset.mem_insert_self _ _)),ih (fun n hn=>hT (Finset.mem_insert_of_mem hn))]
    have hpos:∀ d∈wider13L,0≤wider13LW d∧wider13LW d<169:=by decide +kernel
    rw [Int.emod_eq_of_lt (hpos d (hT (Finset.mem_insert_self _ _))).1 (hpos d (hT (Finset.mem_insert_self _ _))).2]
theorem wider13_full (N:ℤ) : ∃ T⊆wider13U∪wider13L,(13:ℤ)^2∣N+∑ d∈T,((widerD/d:ℕ):ℤ) := by
  let r:Fin 13:=⟨((-N)%13).toNat,by omega⟩
  obtain ⟨A,hA,hr⟩:=wider13U_res r
  have ha:=Finset.mem_powerset.mp hA
  have he:(r.val:ℤ)=(-N)%13:=by dsimp [r];omega
  have hsum:=wider13U_sum A ha
  rw [he] at hr
  have hd:(13:ℤ)∣N+∑ d∈A,((widerD/d:ℕ):ℤ):=by omega
  obtain ⟨x,hx⟩:=hd
  let s:Fin 13:=⟨((-x)%13).toNat,by omega⟩
  obtain ⟨B,hB,hs⟩:=wider13L_res s
  have hb:=Finset.mem_powerset.mp hB
  have hse:(s.val:ℤ)=(-x)%13:=by dsimp [s];omega
  have hbs:=wider13L_sum B hb
  rw [hse] at hs
  have hab:Disjoint wider13U wider13L:=by decide +kernel
  refine ⟨A∪B,Finset.union_subset (ha.trans Finset.subset_union_left) (hb.trans Finset.subset_union_right),?_⟩
  rw [Finset.sum_union (hab.mono ha hb),←add_assoc,hx]
  change (169:ℤ)∣_
  omega
def wider17U : Finset ℕ := {578,867,1156,1734,2023}
def wider17UW (d:ℕ) : ℤ := if d=578 then 23 else if d=867 then 208 else if d=1156 then 156 else if d=1734 then 104 else 213
theorem wider17U_res : ∀ r:Fin 17,∃ T∈wider17U.powerset,(∑ d∈T,wider17UW d)%17=1*(r.val:ℤ) := by decide +kernel
theorem wider17U_nat : ∀ d∈wider17U,(widerD/d)%289=(wider17UW d).toNat := by
  intro d hd
  simp [wider17U] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem wider17U_weight (d:ℕ) (hd:d∈wider17U) :
    ((widerD/d:ℕ):ℤ)%289=wider17UW d := by
  have h:∀ d∈wider17U,0≤wider17UW d:=by decide +kernel
  have hc:((widerD/d%289:ℕ):ℤ)=((wider17UW d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) (wider17U_nat d hd)
  rw [Int.toNat_of_nonneg (h d hd)] at hc
  exact_mod_cast hc
theorem wider17U_sum (T:Finset ℕ) (hT:T⊆wider17U):
    (∑ d∈T,((widerD/d:ℕ):ℤ))%289=(∑ d∈T,wider17UW d)%289 := by
  induction T using Finset.induction_on with
  | empty=>simp
  | @insert d T hd ih =>
    rw [Finset.sum_insert hd,Finset.sum_insert hd,Int.add_emod,Int.add_emod (wider17UW d),
      wider17U_weight d (hT (Finset.mem_insert_self _ _)),ih (fun n hn=>hT (Finset.mem_insert_of_mem hn))]
    have hpos:∀ d∈wider17U,0≤wider17UW d∧wider17UW d<289:=by decide +kernel
    rw [Int.emod_eq_of_lt (hpos d (hT (Finset.mem_insert_self _ _))).1 (hpos d (hT (Finset.mem_insert_self _ _))).2]
def wider17L : Finset ℕ := {357,510,595,748,935,1071,1666}
def wider17LW (d:ℕ) : ℤ := if d=357 then 51 else if d=510 then 238 else if d=595 then 204 else if d=748 then 136 else if d=935 then 51 else if d=1071 then 17 else 238
theorem wider17L_res : ∀ r:Fin 17,∃ T∈wider17L.powerset,(∑ d∈T,wider17LW d)%289=17*(r.val:ℤ) := by decide +kernel
theorem wider17L_nat : ∀ d∈wider17L,(widerD/d)%289=(wider17LW d).toNat := by
  intro d hd
  simp [wider17L] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem wider17L_weight (d:ℕ) (hd:d∈wider17L) :
    ((widerD/d:ℕ):ℤ)%289=wider17LW d := by
  have h:∀ d∈wider17L,0≤wider17LW d:=by decide +kernel
  have hc:((widerD/d%289:ℕ):ℤ)=((wider17LW d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) (wider17L_nat d hd)
  rw [Int.toNat_of_nonneg (h d hd)] at hc
  exact_mod_cast hc
theorem wider17L_sum (T:Finset ℕ) (hT:T⊆wider17L):
    (∑ d∈T,((widerD/d:ℕ):ℤ))%289=(∑ d∈T,wider17LW d)%289 := by
  induction T using Finset.induction_on with
  | empty=>simp
  | @insert d T hd ih =>
    rw [Finset.sum_insert hd,Finset.sum_insert hd,Int.add_emod,Int.add_emod (wider17LW d),
      wider17L_weight d (hT (Finset.mem_insert_self _ _)),ih (fun n hn=>hT (Finset.mem_insert_of_mem hn))]
    have hpos:∀ d∈wider17L,0≤wider17LW d∧wider17LW d<289:=by decide +kernel
    rw [Int.emod_eq_of_lt (hpos d (hT (Finset.mem_insert_self _ _))).1 (hpos d (hT (Finset.mem_insert_self _ _))).2]
theorem wider17_full (N:ℤ) : ∃ T⊆wider17U∪wider17L,(17:ℤ)^2∣N+∑ d∈T,((widerD/d:ℕ):ℤ) := by
  let r:Fin 17:=⟨((-N)%17).toNat,by omega⟩
  obtain ⟨A,hA,hr⟩:=wider17U_res r
  have ha:=Finset.mem_powerset.mp hA
  have he:(r.val:ℤ)=(-N)%17:=by dsimp [r];omega
  have hsum:=wider17U_sum A ha
  rw [he] at hr
  have hd:(17:ℤ)∣N+∑ d∈A,((widerD/d:ℕ):ℤ):=by omega
  obtain ⟨x,hx⟩:=hd
  let s:Fin 17:=⟨((-x)%17).toNat,by omega⟩
  obtain ⟨B,hB,hs⟩:=wider17L_res s
  have hb:=Finset.mem_powerset.mp hB
  have hse:(s.val:ℤ)=(-x)%17:=by dsimp [s];omega
  have hbs:=wider17L_sum B hb
  rw [hse] at hs
  have hab:Disjoint wider17U wider17L:=by decide +kernel
  refine ⟨A∪B,Finset.union_subset (ha.trans Finset.subset_union_left) (hb.trans Finset.subset_union_right),?_⟩
  rw [Finset.sum_union (hab.mono ha hb),←add_assoc,hx]
  change (289:ℤ)∣_
  omega
def wider19U : Finset ℕ := {722,1083,1444,1805,2166}
def wider19UW (d:ℕ) : ℤ := if d=722 then 337 else if d=1083 then 345 else if d=1444 then 349 else if d=1805 then 207 else 353
theorem wider19U_res : ∀ r:Fin 19,∃ T∈wider19U.powerset,(∑ d∈T,wider19UW d)%19=1*(r.val:ℤ) := by decide +kernel
theorem wider19U_nat : ∀ d∈wider19U,(widerD/d)%361=(wider19UW d).toNat := by
  intro d hd
  simp [wider19U] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem wider19U_weight (d:ℕ) (hd:d∈wider19U) :
    ((widerD/d:ℕ):ℤ)%361=wider19UW d := by
  have h:∀ d∈wider19U,0≤wider19UW d:=by decide +kernel
  have hc:((widerD/d%361:ℕ):ℤ)=((wider19UW d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) (wider19U_nat d hd)
  rw [Int.toNat_of_nonneg (h d hd)] at hc
  exact_mod_cast hc
theorem wider19U_sum (T:Finset ℕ) (hT:T⊆wider19U):
    (∑ d∈T,((widerD/d:ℕ):ℤ))%361=(∑ d∈T,wider19UW d)%361 := by
  induction T using Finset.induction_on with
  | empty=>simp
  | @insert d T hd ih =>
    rw [Finset.sum_insert hd,Finset.sum_insert hd,Int.add_emod,Int.add_emod (wider19UW d),
      wider19U_weight d (hT (Finset.mem_insert_self _ _)),ih (fun n hn=>hT (Finset.mem_insert_of_mem hn))]
    have hpos:∀ d∈wider19U,0≤wider19UW d∧wider19UW d<361:=by decide +kernel
    rw [Int.emod_eq_of_lt (hpos d (hT (Finset.mem_insert_self _ _))).1 (hpos d (hT (Finset.mem_insert_self _ _))).2]
def wider19L : Finset ℕ := {817,1026,1102,1653,1710,1748}
def wider19LW (d:ℕ) : ℤ := if d=817 then 323 else if d=1026 then 304 else if d=1102 then 171 else if d=1653 then 114 else if d=1710 then 38 else 304
theorem wider19L_res : ∀ r:Fin 19,∃ T∈wider19L.powerset,(∑ d∈T,wider19LW d)%361=19*(r.val:ℤ) := by decide +kernel
theorem wider19L_nat : ∀ d∈wider19L,(widerD/d)%361=(wider19LW d).toNat := by
  intro d hd
  simp [wider19L] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem wider19L_weight (d:ℕ) (hd:d∈wider19L) :
    ((widerD/d:ℕ):ℤ)%361=wider19LW d := by
  have h:∀ d∈wider19L,0≤wider19LW d:=by decide +kernel
  have hc:((widerD/d%361:ℕ):ℤ)=((wider19LW d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) (wider19L_nat d hd)
  rw [Int.toNat_of_nonneg (h d hd)] at hc
  exact_mod_cast hc
theorem wider19L_sum (T:Finset ℕ) (hT:T⊆wider19L):
    (∑ d∈T,((widerD/d:ℕ):ℤ))%361=(∑ d∈T,wider19LW d)%361 := by
  induction T using Finset.induction_on with
  | empty=>simp
  | @insert d T hd ih =>
    rw [Finset.sum_insert hd,Finset.sum_insert hd,Int.add_emod,Int.add_emod (wider19LW d),
      wider19L_weight d (hT (Finset.mem_insert_self _ _)),ih (fun n hn=>hT (Finset.mem_insert_of_mem hn))]
    have hpos:∀ d∈wider19L,0≤wider19LW d∧wider19LW d<361:=by decide +kernel
    rw [Int.emod_eq_of_lt (hpos d (hT (Finset.mem_insert_self _ _))).1 (hpos d (hT (Finset.mem_insert_self _ _))).2]
theorem wider19_full (N:ℤ) : ∃ T⊆wider19U∪wider19L,(19:ℤ)^2∣N+∑ d∈T,((widerD/d:ℕ):ℤ) := by
  let r:Fin 19:=⟨((-N)%19).toNat,by omega⟩
  obtain ⟨A,hA,hr⟩:=wider19U_res r
  have ha:=Finset.mem_powerset.mp hA
  have he:(r.val:ℤ)=(-N)%19:=by dsimp [r];omega
  have hsum:=wider19U_sum A ha
  rw [he] at hr
  have hd:(19:ℤ)∣N+∑ d∈A,((widerD/d:ℕ):ℤ):=by omega
  obtain ⟨x,hx⟩:=hd
  let s:Fin 19:=⟨((-x)%19).toNat,by omega⟩
  obtain ⟨B,hB,hs⟩:=wider19L_res s
  have hb:=Finset.mem_powerset.mp hB
  have hse:(s.val:ℤ)=(-x)%19:=by dsimp [s];omega
  have hbs:=wider19L_sum B hb
  rw [hse] at hs
  have hab:Disjoint wider19U wider19L:=by decide +kernel
  refine ⟨A∪B,Finset.union_subset (ha.trans Finset.subset_union_left) (hb.trans Finset.subset_union_right),?_⟩
  rw [Finset.sum_union (hab.mono ha hb),←add_assoc,hx]
  change (361:ℤ)∣_
  omega
def widerMenu (p:ℕ) : Finset ℕ :=
  if p=13 then wider13U∪wider13L else if p=17 then wider17U∪wider17L else wider19U∪wider19L
def widerPool : Finset ℕ := widerRows.biUnion widerMenu
theorem widerPool_card:widerPool.card=33:=by decide +kernel
theorem widerPool_sep:∀ d∈widerPool,d+1∉widerPool:=by decide +kernel
theorem widerPool_inside:∀ d∈widerPool,350<d∧d<2190:=by decide +kernel
theorem wider_dis:∀ i∈widerRows,∀ j∈widerRows,i≠j→Disjoint (widerMenu i) (widerMenu j):=by decide +kernel
theorem wider_coprime:∀ i∈widerRows,∀ j∈widerRows,i≠j→∀ d∈widerMenu j,Nat.Coprime (i^2) d:=by decide +kernel
theorem wider_lcm:∀ i∈widerRows,i^2∣widerD:=by
  intro i hi
  simp [widerRows] at hi
  rcases hi with rfl|rfl|rfl
  · exact (show 13^2∣507 by decide).trans (Finset.dvd_lcm (show 507∈Finset.Icc 350 2190 from by decide))
  · exact (show 17^2∣578 by decide).trans (Finset.dvd_lcm (show 578∈Finset.Icc 350 2190 from by decide))
  · exact (show 19^2∣361 by decide).trans (Finset.dvd_lcm (show 361∈Finset.Icc 350 2190 from by decide))
theorem wider_cross:∀ i∈widerRows,∀ j∈widerRows,i≠j→∀ d∈widerMenu j,(i:ℤ)^2∣((widerD/d:ℕ):ℤ):=by
  intro i hi j hj hij d hd
  have hc:=wider_coprime i hi j hj hij d hd
  have hI:=widerPool_inside d (Finset.mem_biUnion.mpr ⟨j,hj,hd⟩)
  have hdiv:d∣widerD:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hI.1.le,hI.2.le⟩)
  have he:widerD=d*(widerD/d):=(Nat.mul_div_cancel' hdiv).symm
  have hm:=wider_lcm i hi
  rw [he] at hm
  exact_mod_cast hc.dvd_of_dvd_mul_left hm
theorem wider_actual (i:ℕ) (hi:i∈widerRows) (N:ℤ):
    ∃ T⊆widerMenu i,(i:ℤ)^2∣N+∑ d∈T,((widerD/d:ℕ):ℤ):=by
  simp [widerRows] at hi
  rcases hi with rfl|rfl|rfl
  · simpa [widerMenu] using wider13_full N
  · simpa [widerMenu] using wider17_full N
  · simpa [widerMenu] using wider19_full N
/-- All three prime-square targets are attainable, for an arbitrary
initial numerator, subject only to the protected-neighbor geometry. -/
theorem wider_full_repair (S:Finset ℕ)
    (hS:S⊆Finset.Icc 350 2190) (hg:compactGapSafe S 350 2190)
    (hprot:∀ d∈widerPool,d-1∈S∧d+1∈S):
    ∃ T⊆widerPool,compactGapSafe ((S\widerPool)∪T) 350 2190 ∧
      ∀ p∈widerRows,(p:ℤ)^2∣∑ d∈(S\widerPool)∪T,((widerD/d:ℕ):ℤ) := by
  apply joint_menu_gap_lift S widerRows widerMenu 350 2190 _ (fun p=>(p:ℤ)^2) hS hg _ widerPool_sep wider_dis wider_cross
  · intro i hi
    exact wider_actual i hi _
  · intro d hd
    exact ⟨(widerPool_inside d hd).1,(widerPool_inside d hd).2,hprot d hd⟩
#print axioms wider_full_repair
end Erdos287.FreeLayerLift
