import CompactDemandGridSubfamily
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def gridConflictEdges (p E M:ℕ) [Fact p.Prime] (D:Finset ℕ):Finset (ℕ×ℕ):=by
  classical
  exact (D ×ˢ D).filter (fun q=>q.1<q.2 ∧ ∃ t∈Finset.Icc 1 (2*M),
      (q.1:ZMod p)⁻¹-(q.2:ZMod p)⁻¹=(t:ZMod p)*(E:ZMod p)⁻¹ ∨
      (q.2:ZMod p)⁻¹-(q.1:ZMod p)⁻¹=(t:ZMod p)*(E:ZMod p)⁻¹)

noncomputable def gridSeparatedSubfamily (p E M:ℕ) [Fact p.Prime] (D:Finset ℕ):Finset ℕ :=
  D\(gridConflictEdges p E M D).image Prod.fst

theorem grid_separated_card (p E M:ℕ) [Fact p.Prime] (D:Finset ℕ):
    D.card-(gridConflictEdges p E M D).card≤(gridSeparatedSubfamily p E M D).card := by

  unfold gridSeparatedSubfamily
  have h:((gridConflictEdges p E M D).image Prod.fst)⊆D:=by
    intro i hi
    obtain ⟨⟨x,y⟩,hq,rfl⟩:=Finset.mem_image.mp hi
    unfold gridConflictEdges at hq
    simp only [Finset.mem_filter,Finset.mem_product] at hq
    exact hq.1.1
  rw [Finset.card_sdiff_of_subset h]
  exact Nat.sub_le_sub_left Finset.card_image_le _

theorem grid_separated_subfamily_property (p E M:ℕ) [Fact p.Prime] (D:Finset ℕ):
    ∀ i∈gridSeparatedSubfamily p E M D,∀ j∈gridSeparatedSubfamily p E M D,i≠j→
      ∀ t:ℕ,0 < t→t≤2*M→
      (i:ZMod p)⁻¹-(j:ZMod p)⁻¹≠(t:ZMod p)*(E:ZMod p)⁻¹ := by

  intro i hi j hj hn t ht hb he
  obtain ⟨hi,hin⟩:=Finset.mem_sdiff.mp hi
  obtain ⟨hj,hjn⟩:=Finset.mem_sdiff.mp hj
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · apply hin
    apply Finset.mem_image.mpr
    refine ⟨(i,j),?_,rfl⟩
    unfold gridConflictEdges
    simp only [Finset.mem_filter,Finset.mem_product]
    exact ⟨⟨hi,hj⟩,hlt,t,Finset.mem_Icc.mpr ⟨ht,hb⟩,Or.inl he⟩
  · apply hjn
    apply Finset.mem_image.mpr
    refine ⟨(j,i),?_,rfl⟩
    unfold gridConflictEdges
    simp only [Finset.mem_filter,Finset.mem_product]
    exact ⟨⟨hj,hi⟩,hlt,t,Finset.mem_Icc.mpr ⟨ht,hb⟩,Or.inr he⟩

theorem grid_conflict_rank (p K E:ℕ) [Fact p.Prime]
    (R D F:Finset ℕ) (w:ℕ→ℕ) (T:ℕ→Finset ℕ)
    (hE:0 < E) (hK:E≤K) (hD:∀ d∈D,0 < d ∧ d≤K) (hp:K < p) (hpM:4*E < p)
    (hF:∀ x∈F,0 < x ∧ x∣E ∧ (w x:ZMod p)=(x:ZMod p)⁻¹)
    (hMass:gridNumerator E F≤2*E)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹)
    (hT:∀ d∈D,T d⊆R\D) (hFR:F⊆R\D)
    (hEq:∀ d∈D,(((∑ x∈D,w x)+(∑ x∈T d,w x):ℕ):ZMod p)=(w d:ZMod p)):
    (D.card-(gridConflictEdges p E (2*E) D).card)*(gridSubsetNumerators E F).card
      ≤(shiftedDemandResidues R D w p).card := by

  let B:=gridSeparatedSubfamily p E (2*E) D
  have hBD:B⊆D:=Finset.sdiff_subset
  have hsep:=grid_separated_subfamily_property p E (2*E) D
  have hr:=inverse_grid_separated_subdemand_rank p K E R D B F w T hE hK hBD
    (fun d hd=>hD d (hBD hd)) hp hpM
    (fun i hi j hj hn t ht hb=>hsep i hi j hj hn t ht (by omega)) hF hMass hw hT hFR hEq
  exact (Nat.mul_le_mul_right _ (grid_separated_card p E (2*E) D)).trans hr

#print axioms grid_separated_card
#print axioms grid_separated_subfamily_property
#print axioms grid_conflict_rank
end Erdos287
