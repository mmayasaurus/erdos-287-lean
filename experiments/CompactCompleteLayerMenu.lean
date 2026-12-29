import CompactJointMenus
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Arbitrary exact digit menus replace the p-1 cardinality criterion,
and may include the top digit. The initial integer is unrestricted. -/
theorem complete_layer_menu (p e:ℕ) (hp:p.Prime) (N:ℤ)
    (R:ℕ→Finset ℕ) (w:ℕ→ℤ) (u:ℕ→ℕ→ℤ)
    (hdis:∀ i<e,∀ j<e,i≠j→Disjoint (R i) (R j))
    (hw:∀ i<e,∀ d∈R i,w d=(p:ℤ)^i*u i d)
    (hmenu:∀ i<e,∀ r:ZMod p,∃ A⊆R i,(∑ d∈A,(u i d:ZMod p))=r) :
    ∃ T⊆(Finset.range e).biUnion R,(p:ℤ)^e∣N+∑ d∈T,w d := by
  classical
  induction e with
  | zero => exact ⟨∅,Finset.empty_subset _,by simp⟩
  | succ e ih =>
    obtain ⟨S,hS,hd⟩:=ih (fun i hi j hj h=>hdis i (by omega) j (by omega) h)
      (fun i hi d h=>hw i (by omega) d h) (fun i hi r=>hmenu i (by omega) r)
    obtain ⟨x,hx⟩:=hd
    obtain ⟨T,hT,hr⟩:=hmenu e (by omega) (-(x:ZMod p))
    have hST:Disjoint S T:=by
      rw [Finset.disjoint_left]
      intro n hn ht
      obtain ⟨i,hi,hir⟩:=Finset.mem_biUnion.mp (hS hn)
      have hlt:=Finset.mem_range.mp hi
      exact Finset.disjoint_left.mp (hdis i (by omega) e (by omega) (by omega)) hir (hT ht)
    refine ⟨S∪T,?_,?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with h|h
      · obtain ⟨i,hi,hir⟩:=Finset.mem_biUnion.mp (hS h)
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by have :=Finset.mem_range.mp hi;omega),hir⟩
      · exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_range.mpr (by omega),hT h⟩
    · rw [Finset.sum_union hST,←add_assoc,hx]
      have hsum:∑ d∈T,w d=(p:ℤ)^e*∑ d∈T,u e d:=by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun d hd=>hw e (by omega) d (hT hd))
      rw [hsum,←mul_add,pow_succ]
      apply mul_dvd_mul_left
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [hr]
      abel

theorem complete_layer_gap_repair (S:Finset ℕ) (a M p e:ℕ) (hp:p.Prime)
    (R:ℕ→Finset ℕ) (w:ℕ→ℤ) (u:ℕ→ℕ→ℤ)
    (hS:S⊆Finset.Icc a M) (hg:compactGapSafe S a M)
    (hprot:∀ d∈(Finset.range e).biUnion R,a<d∧d<M∧d-1∈S∧d+1∈S)
    (hsep:∀ d∈(Finset.range e).biUnion R,d+1∉(Finset.range e).biUnion R)
    (hdis:∀ i<e,∀ j<e,i≠j→Disjoint (R i) (R j))
    (hw:∀ i<e,∀ d∈R i,w d=(p:ℤ)^i*u i d)
    (hmenu:∀ i<e,∀ r:ZMod p,∃ A⊆R i,(∑ d∈A,(u i d:ZMod p))=r) :
    ∃ T⊆(Finset.range e).biUnion R,
      compactGapSafe ((S\((Finset.range e).biUnion R))∪T) a M ∧
      (p:ℤ)^e∣∑ d∈(S\((Finset.range e).biUnion R))∪T,w d := by
  let U:=(Finset.range e).biUnion R
  obtain ⟨T,hT,hm⟩:=complete_layer_menu p e hp (∑ d∈S\U,w d) R w u hdis hw hmenu
  refine ⟨T,hT,(separated_replace_gap S U T a M hS hg hT hprot hsep).2,?_⟩
  have hd:Disjoint (S\U) T:=Finset.disjoint_left.mpr (fun d hd ht=>(Finset.mem_sdiff.mp hd).2 (hT ht))
  rw [Finset.sum_union hd]
  exact hm

/-- Simultaneous full prime-power menus, with no numerical starting
assumption, given exact local coverage, separation and cross-vanishing. -/
theorem complete_multirow_gap_repair (S I:Finset ℕ) (a M:ℕ)
    (e:ℕ→ℕ) (R:ℕ→ℕ→Finset ℕ) (w:ℕ→ℤ) (u:ℕ→ℕ→ℕ→ℤ)
    (hS:S⊆Finset.Icc a M) (hg:compactGapSafe S a M)
    (hp:∀ p∈I,p.Prime)
    (hprot:∀ d∈I.biUnion (fun p=>(Finset.range (e p)).biUnion (R p)),a<d∧d<M∧d-1∈S∧d+1∈S)
    (hsep:∀ d∈I.biUnion (fun p=>(Finset.range (e p)).biUnion (R p)),d+1∉I.biUnion (fun p=>(Finset.range (e p)).biUnion (R p)))
    (hrows:∀ p∈I,∀ q∈I,p≠q→Disjoint ((Finset.range (e p)).biUnion (R p)) ((Finset.range (e q)).biUnion (R q)))
    (hcross:∀ p∈I,∀ q∈I,p≠q→∀ d∈(Finset.range (e q)).biUnion (R q),(p:ℤ)^(e p)∣w d)
    (hdis:∀ p∈I,∀ i<e p,∀ j<e p,i≠j→Disjoint (R p i) (R p j))
    (hw:∀ p∈I,∀ i<e p,∀ d∈R p i,w d=(p:ℤ)^i*u p i d)
    (hmenu:∀ p∈I,∀ i<e p,∀ r:ZMod p,∃ A⊆R p i,(∑ d∈A,(u p i d:ZMod p))=r) :
    ∃ T⊆I.biUnion (fun p=>(Finset.range (e p)).biUnion (R p)),
      compactGapSafe ((S\I.biUnion (fun p=>(Finset.range (e p)).biUnion (R p)))∪T) a M ∧
      ∀ p∈I,(p:ℤ)^(e p)∣∑ d∈(S\I.biUnion (fun p=>(Finset.range (e p)).biUnion (R p)))∪T,w d := by
  apply joint_menu_gap_lift S I (fun p=>(Finset.range (e p)).biUnion (R p)) a M w (fun p=>(p:ℤ)^(e p)) hS hg hprot hsep hrows hcross
  intro p hp'
  exact complete_layer_menu p (e p) (hp p hp') _ (R p) w (u p) (hdis p hp') (hw p hp') (hmenu p hp')

#print axioms complete_layer_menu
#print axioms complete_layer_gap_repair
#print axioms complete_multirow_gap_repair
end Erdos287.FreeLayerLift
