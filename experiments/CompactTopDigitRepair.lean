import CompactJointMenuFixture
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def top13 : Finset ℕ := {507,676,845,1183}
def enlarged13 : Finset ℕ := menu3 13∪top13

def top13Weight (d:ℕ) : ℤ := if d=507 then 149 else if d=676 then 154 else if d=845 then 157 else 88

theorem top13_weight_nat : ∀ d∈top13,(exampleD/d)%169=(top13Weight d).toNat := by
  intro d hd
  simp [top13] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide +kernel

theorem top13_weight (d:ℕ) (hd:d∈top13) : ((exampleD/d:ℕ):ℤ)%169=top13Weight d := by
  have h:=top13_weight_nat d hd
  have h0:∀ d∈top13,0≤top13Weight d:=by decide +kernel
  have hc:((exampleD/d%169:ℕ):ℤ)=((top13Weight d).toNat:ℤ):=congrArg (fun n:ℕ=>(n:ℤ)) h
  rw [Int.toNat_of_nonneg (h0 d hd)] at hc
  exact_mod_cast hc

theorem top13_sum (T:Finset ℕ) (hT:T⊆top13) :
    (∑ d∈T,((exampleD/d:ℕ):ℤ))%169=(∑ d∈T,top13Weight d)%169 := by
  induction T using Finset.induction_on with
  | empty=>simp
  | @insert d T hd ih =>
    rw [Finset.sum_insert hd,Finset.sum_insert hd,Int.add_emod,Int.add_emod (top13Weight d),
      top13_weight d (hT (Finset.mem_insert_self _ _)),ih (fun n hn=>hT (Finset.mem_insert_of_mem hn))]
    have hpos:∀ d∈top13,0≤top13Weight d∧top13Weight d<169:=by decide +kernel
    rw [Int.emod_eq_of_lt (hpos d (hT (Finset.mem_insert_self _ _))).1 (hpos d (hT (Finset.mem_insert_self _ _))).2]

theorem top13_cover : ∀ r:Fin 13,∃ T∈top13.powerset,(∑ d∈T,top13Weight d)%13=(r.val:ℤ) := by decide +kernel
theorem top13_actual (N:ℤ) : ∃ T⊆top13,(13:ℤ)∣N+∑ d∈T,((exampleD/d:ℕ):ℤ) := by
  let r:Fin 13:=⟨((-N)%13).toNat,by omega⟩
  obtain ⟨T,hT,hr⟩:=top13_cover r
  have hs:=Finset.mem_powerset.mp hT
  refine ⟨T,hs,?_⟩
  have he:(r.val:ℤ)=(-N)%13:=by dsimp [r];omega
  have hh:=top13_sum T hs
  rw [he] at hr
  omega

/-- The upper menu is sufficient to eliminate the starting digit
assumption; the lower menu then clears the second digit. -/
theorem full13_actual (N:ℤ) : ∃ T⊆enlarged13,(13:ℤ)^2∣N+∑ d∈T,((exampleD/d:ℕ):ℤ) := by
  obtain ⟨A,hA,ha⟩:=top13_actual N
  obtain ⟨B,hB,hb⟩:=menu3_actual 13 (by decide) (N+∑ d∈A,((exampleD/d:ℕ):ℤ)) ha
  have hdis:Disjoint top13 (menu3 13):=by decide +kernel
  have hd:Disjoint A B:=hdis.mono hA hB
  refine ⟨A∪B,?_,?_⟩
  · exact Finset.union_subset (hA.trans Finset.subset_union_right) (hB.trans Finset.subset_union_left)
  · rw [Finset.sum_union hd,←add_assoc]
    exact hb

def menu18 (p:ℕ) : Finset ℕ := if p=13 then enlarged13 else menu3 p
def pool18 : Finset ℕ := rows3.biUnion menu18
theorem pool18_card : pool18.card=18 := by decide +kernel
theorem pool18_sep : ∀ d∈pool18,d+1∉pool18 := by decide +kernel
theorem pool18_inside : ∀ d∈pool18,350<d∧d<1600 := by decide +kernel
theorem menu18_dis : ∀ i∈rows3,∀ j∈rows3,i≠j→Disjoint (menu18 i) (menu18 j) := by decide +kernel
theorem menu18_coprime : ∀ i∈rows3,∀ j∈rows3,i≠j→∀ d∈menu18 j,Nat.Coprime (i^2) d := by decide +kernel
theorem menu18_cross : ∀ i∈rows3,∀ j∈rows3,i≠j→∀ d∈menu18 j,(i:ℤ)^2∣((exampleD/d:ℕ):ℤ) := by
  intro i hi j hj hij d hd
  have hcop:=menu18_coprime i hi j hj hij d hd
  have hI:=pool18_inside d (Finset.mem_biUnion.mpr ⟨j,hj,hd⟩)
  have hdiv:d∣exampleD:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hI.1.le,hI.2.le⟩)
  have he:exampleD=d*(exampleD/d):=(Nat.mul_div_cancel' hdiv).symm
  have hm:=menu3_lcm i hi
  rw [he] at hm
  exact_mod_cast hcop.dvd_of_dvd_mul_left hm

theorem enlarged_three_repair (S:Finset ℕ)
    (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600)
    (hprot:∀ d∈pool18,d-1∈S∧d+1∈S)
    (hN:∀ p∈rows3,p≠13→(p:ℤ)∣∑ d∈S\pool18,((exampleD/d:ℕ):ℤ)) :
    ∃ T⊆pool18,compactGapSafe ((S\pool18)∪T) 350 1600 ∧
      ∀ p∈rows3,(p:ℤ)^2∣∑ d∈(S\pool18)∪T,((exampleD/d:ℕ):ℤ) := by
  apply joint_menu_gap_lift S rows3 menu18 350 1600 _ (fun p=>(p:ℤ)^2) hS hg _ pool18_sep menu18_dis menu18_cross
  · intro i hi
    by_cases h:i=13
    · subst i
      simpa [menu18,pool18] using full13_actual (∑ d∈S\pool18,((exampleD/d:ℕ):ℤ))
    · simpa [menu18,h,pool18] using menu3_actual i hi _ (hN i hi h)
  · intro d hd
    exact ⟨(pool18_inside d hd).1,(pool18_inside d hd).2,hprot d hd⟩

#print axioms full13_actual
#print axioms enlarged_three_repair
end Erdos287.FreeLayerLift
