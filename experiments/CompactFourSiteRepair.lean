import CompactResidueProtectionFixture
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def four13 : Finset ℕ := {351,377,988,1599}
theorem four13_sub : four13 ⊆ protected13 := by decide +kernel

/-- A complete digit menu may need considerably fewer than p-1 sites. -/
theorem exact_menu_gap_lift (S U:Finset ℕ) (a M p:ℕ) (w:ℕ→ℤ)
    (hS:S⊆Finset.Icc a M) (hg:compactGapSafe S a M)
    (hU:∀ d∈U,a<d∧d<M∧d-1∈S∧d+1∈S)
    (hsep:∀ d∈U,d+1∉U)
    (hN:(p:ℤ)∣∑ d∈S\U,w d)
    (hmenu:∀ x:ℤ,∃ T⊆U,(p:ℤ)^2∣(p:ℤ)*x+∑ d∈T,w d) :
    ∃ T⊆U,compactGapSafe ((S\U)∪T) a M ∧
      (p:ℤ)^2∣∑ d∈(S\U)∪T,w d := by
  obtain ⟨x,hx⟩:=hN
  obtain ⟨T,hT,hmod⟩:=hmenu x
  refine ⟨T,hT,(separated_replace_gap S U T a M hS hg hT hU hsep).2,?_⟩
  have hd:Disjoint (S\U) T:=Finset.disjoint_left.mpr (fun d hd ht=>(Finset.mem_sdiff.mp hd).2 (hT ht))
  rw [Finset.sum_union hd,hx]
  exact hmod

theorem four_weight_351 : (exampleD/351)%169=65 := by decide +kernel
theorem four_weight_377 : (exampleD/377)%169=78 := by decide +kernel
theorem four_weight_988 : (exampleD/988)%169=52 := by decide +kernel
theorem four_weight_1599 : (exampleD/1599)%169=39 := by decide +kernel

def fourWeight (d:ℕ) : ℤ := if d=351 then 65 else if d=377 then 78 else if d=988 then 52 else 39

theorem fourResidueMenu : ∀ r:Fin 13,∃ T ∈ four13.powerset,
    (∑ d∈T,fourWeight d)%169=13*(r.val:ℤ) := by decide +kernel

theorem fourWeight_mod (d:ℕ) (hd:d∈four13) :
    ((exampleD/d:ℕ):ℤ)%169=fourWeight d := by
  simp [four13] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · change ((exampleD/351:ℕ):ℤ)%169=65
    exact_mod_cast four_weight_351
  · change ((exampleD/377:ℕ):ℤ)%169=78
    exact_mod_cast four_weight_377
  · change ((exampleD/988:ℕ):ℤ)%169=52
    exact_mod_cast four_weight_988
  · change ((exampleD/1599:ℕ):ℤ)%169=39
    exact_mod_cast four_weight_1599

theorem four_sum_mod (T:Finset ℕ) (hT:T⊆four13) :
    (∑ d∈T,((exampleD/d:ℕ):ℤ))%169=(∑ d∈T,fourWeight d)%169 := by
  induction T using Finset.induction_on with
  | empty=>simp
  | @insert d T hd ih =>
    rw [Finset.sum_insert hd,Finset.sum_insert hd,Int.add_emod,Int.add_emod (fourWeight d),
      fourWeight_mod d (hT (Finset.mem_insert_self _ _)),ih (fun n hn=>hT (Finset.mem_insert_of_mem hn))]
    have hpos:0≤fourWeight d∧fourWeight d<169:=by
      unfold fourWeight
      split <;> omega
    rw [Int.emod_eq_of_lt hpos.1 hpos.2]

theorem four_actual_menu (x:ℤ) : ∃ T⊆four13,
    (13:ℤ)^2∣13*x+∑ d∈T,((exampleD/d:ℕ):ℤ) := by
  let r:Fin 13:=⟨((-x)%13).toNat,by omega⟩
  obtain ⟨T,hT,hres⟩:=fourResidueMenu r
  have hsub:=Finset.mem_powerset.mp hT
  refine ⟨T,hsub,?_⟩
  have hr:(r.val:ℤ)=(-x)%13:=by dsimp [r]; omega
  have hh:=four_sum_mod T hsub
  rw [hres,hr] at hh
  change (169:ℤ)∣_
  omega

theorem four_gap_lift (S:Finset ℕ)
    (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600)
    (hprot:∀ d∈four13,d-1∈S∧d+1∈S)
    (hN:(13:ℤ)∣∑ d∈S\four13,((exampleD/d:ℕ):ℤ)) :
    ∃ T⊆four13,compactGapSafe ((S\four13)∪T) 350 1600 ∧
      (13:ℤ)^2∣∑ d∈(S\four13)∪T,((exampleD/d:ℕ):ℤ) := by
  apply exact_menu_gap_lift S four13 350 1600 13 _ hS hg _ _ hN four_actual_menu
  · intro d hd
    have h:= (Finset.mem_filter.mp (four13_sub hd)).2
    exact ⟨h.1,h.2,hprot d hd⟩
  · exact (by decide +kernel : ∀ d∈four13,d+1∉four13)
#print axioms four_gap_lift
end Erdos287.FreeLayerLift
