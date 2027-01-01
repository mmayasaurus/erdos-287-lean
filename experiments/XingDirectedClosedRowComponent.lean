import XingRegionDisjointRows
import XingRestoreDirectedMinimal
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- An entire closed component of disjoint, equal-mass rows can be
restored simultaneously. Internal contact cycles do not prevent
restoration; the only obstruction is a changed exterior neighbor. -/
theorem xing_directed_closed_row_component (A B:Finset ℕ) (a M:ℕ) (I:Finset ℕ)
    (R:ℕ→Finset ℕ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAb:∀ n∈A,0<n∧n≤M) (hBb:∀ n∈B,0<n∧n≤M)
    (hd:∀ i∈I,∀ j∈I,i≠j→Disjoint (R i) (R j))
    (hm:∀ i∈I,(∑ n∈A∩R i,(1:ℚ)/n)=∑ n∈B∩R i,(1:ℚ)/n)
    (hcontact:∀ i : ℕ, a ≤ i → i < M →
      (i∈I.biUnion R∧i+1∉I.biUnion R→¬(i∉A∧i∈B∧i+1∈A∧i+1∉B))∧
      (i∉I.biUnion R∧i+1∈I.biUnion R→¬(i∈A∧i∉B∧i+1∉A∧i+1∈B)))
    (hmin:∀ C:Finset ℕ,(∀ n∈C,0<n∧n≤M)→gapSafe C a M→
      (∑ n∈C,(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n→
      ((A\B)∪(B\A)).card≤((A\C)∪(C\A)).card):
    ∀ i∈I,∀ n∈R i,n∈A↔n∈B := by
  intro i hi n hn
  have hm' := xing_region_disjoint_rows A B I R hd hm
  exact xing_restore_directed_minimal A B (I.biUnion R) a M hA hB hAb hBb hm' hcontact hmin n
    (Finset.mem_biUnion.mpr ⟨i,hi,hn⟩)
#print axioms xing_directed_closed_row_component
end
end Erdos287
