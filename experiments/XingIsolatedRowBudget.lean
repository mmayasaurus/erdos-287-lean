import XingRowBoundaryCount
import XingRowNoInternalArrow
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Every changed isolated short row needs an external removal, and
each such removal can serve at most two rows. -/
theorem xing_isolated_row_budget (A B:Finset ℕ) (a M:ℕ) (I:Finset ℕ)
    (R:ℕ→Finset ℕ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAb:∀ n∈A,0<n∧n≤M) (hBb:∀ n∈B,0<n∧n≤M)
    (hd:∀ i∈I,∀ j∈I,i≠j→Disjoint (R i) (R j))
    (hm:∀ i∈I,(∑ n∈A∩R i,(1:ℚ)/n)=∑ n∈B∩R i,(1:ℚ)/n)
    (hmin:∀ C:Finset ℕ,(∀ n∈C,0<n∧n≤M)→gapSafe C a M→
      (∑ n∈C,(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n→
      ((A\B)∪(B\A)).card≤((A\C)∪(C\A)).card)
    (hnocross:∀ i∈I,∀ j∈I,Relation.ReflTransGen (xingRowArrow A B R) i j→i=j):
    (I.filter (fun r=>∃ n∈R r,¬(n∈A↔n∈B))).card ≤
      2*((A\B)\I.biUnion R).card := by
  let J:=I.filter (fun r=>∃ n∈R r,¬(n∈A↔n∈B))
  let E:=(A\B)\I.biUnion R
  apply xing_row_boundary_count A B E J R
  · intro i hi j hj hne
    exact hd i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
  · intro r hr
    obtain ⟨hrI,hch⟩:=Finset.mem_filter.mp hr
    obtain ⟨x,hx,y,hy,hxa,hxb,hya,hyb,hxy⟩:=
      xing_no_cross_direct_exit A B a M I R r hrI hA hB hAb hBb hd hm hmin hch hnocross
    exact ⟨x,hx,y,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hya,hyb⟩,hy⟩,hxa,hxb,hya,hyb,hxy⟩
#print axioms xing_isolated_row_budget
end
end Erdos287
