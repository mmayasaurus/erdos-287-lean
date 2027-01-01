import ChenRowGapCrossExact
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A fixed first-row pattern converts every cross-row gap edge
into a mandatory site in the other row. This produces an exact
conditional residual problem, not merely a product upper bound. -/
def crossDemand (U V A:Finset ℕ):Finset ℕ :=
  V.filter (fun n=>(n+1∈U ∧ n+1∉A)∨(0<n∧n-1∈U∧n-1∉A))

theorem cross_gap_iff_demands (U V A B:Finset ℕ):
    rowCrossGap U V A B ↔ crossDemand U V A⊆B:=by
  constructor
  · intro h n hn
    obtain ⟨hv,hh⟩:=Finset.mem_filter.mp hn
    rcases hh with ⟨hu,hna⟩|⟨h0,hu,hna⟩
    · exact (h.2 n hv hu).resolve_right hna
    · have he:n-1+1=n:=by omega
      have hh:=h.1 (n-1) hu (by rwa [he])
      rw [he] at hh
      exact hh.resolve_left hna
  · intro h
    refine ⟨?_,?_⟩
    · intro n hn hv
      by_cases ha:n∈A
      · exact Or.inl ha
      · right
        apply h
        exact Finset.mem_filter.mpr ⟨hv,Or.inr ⟨by omega,by simpa using hn,by simpa using ha⟩⟩
    · intro n hn hu
      by_cases ha:n+1∈A
      · exact Or.inr ha
      · exact Or.inl (h (Finset.mem_filter.mpr ⟨hn,Or.inl ⟨hu,ha⟩⟩))

theorem row_gap_cross_demand_exact (U V A B:Finset ℕ) (a M:ℕ)
    (hd:Disjoint U V) (hcover:U∪V=Finset.Icc a M)
    (hA:A⊆U) (hB:B⊆V):
    gapSafe (A∪B) a M ↔
      a∈A∪B∧M∈A∪B∧rowGapSafe U A∧rowGapSafe V B∧crossDemand U V A⊆B := by
  rw [row_gap_glue_exact U V A B a M hd hcover hA hB,cross_gap_iff_demands]

#print axioms cross_gap_iff_demands
#print axioms row_gap_cross_demand_exact
end
end Erdos287
