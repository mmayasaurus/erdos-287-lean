import ChenGapLocalConflictPrune
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Missing neighbor constraints between two disjoint rows are
exactly the cross-edge constraints. Together with internal rows
and endpoints they characterize the original gap rule. -/
def rowCrossGap (U V A B:Finset ℕ):Prop :=
    (∀ n∈U,n+1∈V→n∈A∨n+1∈B) ∧ (∀ n∈V,n+1∈U→n∈B∨n+1∈A)

theorem row_gap_glue_exact (U V A B:Finset ℕ) (a M:ℕ)
    (hd:Disjoint U V) (hcover:U∪V=Finset.Icc a M)
    (hA:A⊆U) (hB:B⊆V):
    gapSafe (A∪B) a M ↔
      a∈A∪B∧M∈A∪B∧rowGapSafe U A∧rowGapSafe V B∧rowCrossGap U V A B := by
  have hmemU (n:ℕ) (hn:n∈U):n∈A∪B↔n∈A:=by
    constructor
    · intro h
      exact (Finset.mem_union.mp h).resolve_right (fun h=>Finset.disjoint_left.mp hd hn (hB h))
    · exact Finset.mem_union_left _
  have hmemV (n:ℕ) (hn:n∈V):n∈A∪B↔n∈B:=by
    constructor
    · intro h
      exact (Finset.mem_union.mp h).resolve_left (fun h=>Finset.disjoint_left.mp hd (hA h) hn)
    · exact Finset.mem_union_right _
  have hI (n:ℕ) (hn:n∈U∨n∈V):a≤n∧n≤M:=Finset.mem_Icc.mp (by rw [←hcover];exact Finset.mem_union.mpr hn)
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_,?_,⟨?_,?_⟩⟩
    · intro n hn hm
      rcases h.2.2 n (hI n (Or.inl hn)).1 (by have hh:=(hI (n+1) (Or.inl hm)).2;omega) with hl|hr
      · exact Or.inl ((hmemU n hn).mp hl)
      · exact Or.inr ((hmemU (n+1) hm).mp hr)
    · intro n hn hm
      rcases h.2.2 n (hI n (Or.inr hn)).1 (by have hh:=(hI (n+1) (Or.inr hm)).2;omega) with hl|hr
      · exact Or.inl ((hmemV n hn).mp hl)
      · exact Or.inr ((hmemV (n+1) hm).mp hr)
    · intro n hn hm
      rcases h.2.2 n (hI n (Or.inl hn)).1 (by have hh:=(hI (n+1) (Or.inr hm)).2;omega) with hl|hr
      · exact Or.inl ((hmemU n hn).mp hl)
      · exact Or.inr ((hmemV (n+1) hm).mp hr)
    · intro n hn hm
      rcases h.2.2 n (hI n (Or.inr hn)).1 (by have hh:=(hI (n+1) (Or.inl hm)).2;omega) with hl|hr
      · exact Or.inl ((hmemV n hn).mp hl)
      · exact Or.inr ((hmemU (n+1) hm).mp hr)
  · rintro ⟨ha,hM,hA',hB',hcross⟩
    refine ⟨ha,hM,?_⟩
    intro n hn hm
    have h1:n∈U∪V:=by rw [hcover];exact Finset.mem_Icc.mpr ⟨hn,hm.le⟩
    have h2:n+1∈U∪V:=by rw [hcover];exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    rcases Finset.mem_union.mp h1 with h1|h1 <;> rcases Finset.mem_union.mp h2 with h2|h2
    · exact (hA' n h1 h2).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
    · exact (hcross.1 n h1 h2).imp (Finset.mem_union_left _) (Finset.mem_union_right _)
    · exact (hcross.2 n h1 h2).imp (Finset.mem_union_right _) (Finset.mem_union_left _)
    · exact (hB' n h1 h2).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
#print axioms row_gap_glue_exact
end
end Erdos287
