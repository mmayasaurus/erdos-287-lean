import XingRowBoundaryCount
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A collection of pairwise disjoint terminal groups, each with at
least one active row, needs an exterior removal for each group up to
the geometric factor two. Internal contacts may occur freely. -/
theorem xing_terminal_component_budget (A B:Finset ℕ) (a M:ℕ) (I:Finset ℕ)
    (R:ℕ→Finset ℕ) (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAb:∀ n∈A,0<n∧n≤M) (hBb:∀ n∈B,0<n∧n≤M)
    (hd:∀ i∈I,∀ j∈I,i≠j→Disjoint (R i) (R j))
    (hm:∀ i∈I,(∑ n∈A∩R i,(1:ℚ)/n)=∑ n∈B∩R i,(1:ℚ)/n)
    (hmin:∀ C:Finset ℕ,(∀ n∈C,0<n∧n≤M)→gapSafe C a M→
      (∑ n∈C,(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n→
      ((A\B)∪(B\A)).card≤((A\C)∪(C\A)).card)
    (hchange:∀ i∈I,∃ n∈R i,¬(n∈A↔n∈B))
    (hterminal:∀ i∈I,∀ j∈I,i≠j→¬xingRowArrow A B R i j):
    I.card≤2*((A\B)\I.biUnion R).card := by
  let E:=(A\B)\I.biUnion R
  apply xing_row_boundary_count A B E I R hd
  intro r hr
  by_contra! h
  have hc:∀ i : ℕ,a ≤ i → i < M →
      (i∈R r∧i+1∉R r→¬(i∉A∧i∈B∧i+1∈A∧i+1∉B))∧
      (i∉R r∧i+1∈R r→¬(i∈A∧i∉B∧i+1∉A∧i+1∈B)) := by
    intro i ha hm
    constructor
    · rintro ⟨h1,h2⟩ ⟨hia,hib,hja,hjb⟩
      by_cases hh:i+1∈I.biUnion R
      · obtain ⟨j,hj,hij⟩:=Finset.mem_biUnion.mp hh
        have hne:r≠j:=fun he=>h2 (he ▸ hij)
        exact hterminal r hr j hj hne ⟨i,h1,i+1,hij,hia,hib,hja,hjb,Or.inl rfl⟩
      · exact (h i h1 (i+1) (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hja,hjb⟩,hh⟩) hia hib hja hjb).1 rfl
    · rintro ⟨h1,h2⟩ ⟨hia,hib,hja,hjb⟩
      by_cases hh:i∈I.biUnion R
      · obtain ⟨j,hj,hij⟩:=Finset.mem_biUnion.mp hh
        have hne:r≠j:=fun he=>h1 (he ▸ hij)
        exact hterminal r hr j hj hne ⟨i+1,h2,i,hij,hja,hjb,hia,hib,Or.inr rfl⟩
      · exact (h (i+1) h2 i (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hia,hib⟩,hh⟩) hja hjb hia hib).2 rfl
  obtain ⟨n,hn,hne⟩:=hchange r hr
  exact hne (xing_restore_directed_minimal A B (R r) a M hA hB hAb hBb (hm r hr) hc hmin n hn)
#print axioms xing_terminal_component_budget
end
end Erdos287
