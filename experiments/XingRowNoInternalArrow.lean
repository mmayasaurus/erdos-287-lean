import XingActualLogRowExit
open scoped BigOperators
namespace Erdos287
open Classical
/-- With no directed contacts between rows, every active short row
needs a direct neighbor in the uncovered external removal set. -/
theorem xing_arrow_reflexive_of_no_cross (A B:Finset ℕ) (R:ℕ→Finset ℕ)
    (h:∀ i j,xingRowArrow A B R i j→i=j) (i j:ℕ)
    (hr:Relation.ReflTransGen (xingRowArrow A B R) i j):i=j := by
  induction hr with
  | refl => rfl
  | tail _ he ih => exact ih.trans (h _ _ he)
#print axioms xing_arrow_reflexive_of_no_cross

/-- If every reachable pair in the active row family is identical,
the directed exit yields a direct exit for every changed row. -/
theorem xing_no_cross_direct_exit (A B:Finset ℕ) (a M:ℕ) (I:Finset ℕ)
    (R:ℕ→Finset ℕ) (r:ℕ) (hr:r∈I)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAb:∀ n∈A,0<n∧n≤M) (hBb:∀ n∈B,0<n∧n≤M)
    (hd:∀ i∈I,∀ j∈I,i≠j→Disjoint (R i) (R j))
    (hm:∀ i∈I,(∑ n∈A∩R i,(1:ℚ)/n)=∑ n∈B∩R i,(1:ℚ)/n)
    (hmin:∀ C:Finset ℕ,(∀ n∈C,0<n∧n≤M)→gapSafe C a M→
      (∑ n∈C,(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n→
      ((A\B)∪(B\A)).card≤((A\C)∪(C\A)).card)
    (hchange:∃ n∈R r,¬(n∈A↔n∈B))
    (hnocross:∀ i∈I,∀ j∈I,Relation.ReflTransGen (xingRowArrow A B R) i j→i=j):
    ∃ x∈R r,∃ y, y∉I.biUnion R ∧ x∉A ∧ x∈B ∧ y∈A ∧ y∉B ∧
      (x+1=y∨y+1=x) := by
  obtain ⟨j,hj,hreach,he⟩:=xing_directed_exit A B a M I R r hr hA hB hAb hBb hd hm hmin hchange
  have h:=hnocross r hr j hj hreach
  simpa [←h] using he
#print axioms xing_no_cross_direct_exit
end Erdos287
