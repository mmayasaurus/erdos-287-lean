import SafeEvenBaseline
import AffineSharedGrid
open scoped BigOperators
namespace Erdos287

/-- A separated forbidden set and a safe even reserve allow arbitrary
additional omissions without breaking the gap rule. This is the exact
finite bridge for a smooth-reservoir lifting attempt. -/
theorem even_reserve_exact_target (a M:ℕ) (H B:Finset ℕ)
    (ha:a≤M) (hH:H⊆Finset.Icc a M) (hend:a∉H ∧ M∉H)
    (hsep:separatedHoles H)
    (hB:B⊆safeEvenBaseline (Finset.Icc a M) H ∅ a M)
    (hs:gridMass B=gridMass (Finset.Icc a M\H)-1) :
    gapSafe (Finset.Icc a M\(H∪B)) a M ∧ gridMass (Finset.Icc a M\(H∪B))=1 := by
  classical
  let U:=safeEvenBaseline (Finset.Icc a M) H ∅ a M
  have hp:=safe_even_baseline_properties (Finset.Icc a M) H ∅ H a M (Finset.Subset.refl _)
  change U⊆Finset.Icc a M\H ∧ a∉U ∧ M∉U ∧ separatedHoles U ∧ _ at hp
  have hB':B⊆Finset.Icc a M\H:=hB.trans hp.1
  have hd:Disjoint H B:=Finset.disjoint_left.mpr (fun n hn hnb=>(Finset.mem_sdiff.mp (hB' hnb)).2 hn)
  have hsep':separatedHoles (H∪B):=by
    intro i hi hi'
    rcases Finset.mem_union.mp hi with hh|hb
    · rcases Finset.mem_union.mp hi' with hh'|hb'
      · exact hsep i hh hh'
      · have hn: i+1-1∉H:=(hp.2.2.2.2 (i+1) (hB hb')).2.1
        exact hn (by simpa using hh)
    · rcases Finset.mem_union.mp hi' with hh'|hb'
      · exact (hp.2.2.2.2 i (hB hb)).2.2.1 hh'
      · exact hp.2.2.2.1 i (hB hb) (hB hb')
  refine ⟨?_,?_⟩
  · refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,ha⟩,?_⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨ha,le_rfl⟩,?_⟩,?_⟩
    · intro hn; exact (Finset.mem_union.mp hn).elim hend.1 (fun h=>hp.2.1 (hB h))
    · intro hn; exact (Finset.mem_union.mp hn).elim hend.2 (fun h=>hp.2.2.1 (hB h))
    · intro i hi hm
      by_cases hb:i∈H∪B
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,fun h=>hsep' i hb h⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hm.le⟩,hb⟩)
  · have h:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) hB'
    have he:(Finset.Icc a M\H)\B=Finset.Icc a M\(H∪B):=by ext n;simp;tauto
    rw [he] at h
    unfold gridMass at *
    linarith

#print axioms even_reserve_exact_target
end Erdos287
