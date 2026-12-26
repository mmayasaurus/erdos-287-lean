import HighContactCoreBound
open scoped BigOperators
namespace Erdos287

/-- Every selected high carrier not adjacent to another high carrier
is optional as far as gap constraints alone are concerned. Conversely
the contact core plus endpoints is a sufficient geometric cover. -/
theorem high_contact_cover_sufficient (H T:Finset ℕ) (a M:ℕ)
    (hT:T⊆H) (ha:a∈H→a∈T) (hM:M∈H→M∈T)
    (hcover:∀ n∈H,n+1∈H→n∈T ∨ n+1∈T) :
    a∉H\T ∧ M∉H\T ∧ separatedHoles (H\T) := by
  refine ⟨fun hh=>(Finset.mem_sdiff.mp hh).2 (ha (Finset.mem_sdiff.mp hh).1),
    fun hh=>(Finset.mem_sdiff.mp hh).2 (hM (Finset.mem_sdiff.mp hh).1),?_⟩
  intro n hn hn'
  exact (hcover n (Finset.mem_sdiff.mp hn).1 (Finset.mem_sdiff.mp hn').1).elim
    (Finset.mem_sdiff.mp hn).2 (Finset.mem_sdiff.mp hn').2

/-- A small sufficient selected geometric core is known explicitly.
Arithmetic compatibility of this core is a separate question. -/
theorem high_geometric_core_bound (P:Finset ℕ) (Q:ℕ→ℕ) (a M:ℕ)
    (hq:∀ p∈P,1<Q p)
    (hc:∀ p∈P,∀ q∈P,p≠q→(Q p).Coprime (Q q) ∧ M<Q p*Q q) :
    let H:=highCarrierSupport (Finset.Icc 1 M) P Q
    ∃ T⊆H,T.card≤2*P.card*(P.card-1)+2 ∧
      a∉H\T ∧ M∉H\T ∧ separatedHoles (H\T) := by
  classical
  dsimp only
  let H:=highCarrierSupport (Finset.Icc 1 M) P Q
  let C:=H.filter (fun n=>n-1∈H ∨ n+1∈H)
  let T:=C∪(H∩{a,M})
  have hC:C.card≤2*P.card*(P.card-1):=high_contact_core_bound P Q M hq hc
  have hT:T⊆H:=Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_left
  refine ⟨T,hT,?_,high_contact_cover_sufficient H T a M hT ?_ ?_ ?_⟩
  · have hh: (H∩{a,M}).card≤2:=by
      have h:=Finset.card_le_card (show H∩{a,M}⊆({a,M}:Finset ℕ) from Finset.inter_subset_right)
      exact h.trans ((Finset.card_insert_le a ({M}:Finset ℕ)).trans (by simp))
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hC hh)
  · intro ha
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha,by simp⟩)
  · intro hM
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hM,by simp⟩)
  · intro n hn hn'
    exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,Or.inr hn'⟩))
#print axioms high_contact_cover_sufficient
#print axioms high_geometric_core_bound
end Erdos287
