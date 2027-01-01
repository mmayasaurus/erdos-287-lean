import XingDirectedClosedRowComponent
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A directed dependency from an addition in row i to an adjacent
removal in row j. -/
def xingRowArrow (A B:Finset ℕ) (R:ℕ→Finset ℕ) (i j:ℕ) : Prop :=
  ∃ x∈R i,∃ y∈R j,x∉A ∧ x∈B ∧ y∈A ∧ y∉B ∧ (x+1=y∨y+1=x)

/-- If a changed row is part of a minimal exact repair, it must have
a reachable directed exit to an uncovered removal. All disjoint
equal-mass internal rows reachable from it could otherwise be restored. -/
theorem xing_directed_exit (A B:Finset ℕ) (a M:ℕ) (I:Finset ℕ)
    (R:ℕ→Finset ℕ) (r:ℕ) (hr:r∈I)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAb:∀ n∈A,0<n∧n≤M) (hBb:∀ n∈B,0<n∧n≤M)
    (hd:∀ i∈I,∀ j∈I,i≠j→Disjoint (R i) (R j))
    (hm:∀ i∈I,(∑ n∈A∩R i,(1:ℚ)/n)=∑ n∈B∩R i,(1:ℚ)/n)
    (hmin:∀ C:Finset ℕ,(∀ n∈C,0<n∧n≤M)→gapSafe C a M→
      (∑ n∈C,(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n→
      ((A\B)∪(B\A)).card≤((A\C)∪(C\A)).card)
    (hchange:∃ n∈R r,¬(n∈A↔n∈B)):
    ∃ j∈I,Relation.ReflTransGen (xingRowArrow A B R) r j ∧
      ∃ x∈R j,∃ y, y∉I.biUnion R ∧ x∉A ∧ x∈B ∧ y∈A ∧ y∉B ∧
        (x+1=y∨y+1=x) := by
  let J:=I.filter fun j=>Relation.ReflTransGen (xingRowArrow A B R) r j
  have hj:J⊆I:=Finset.filter_subset _ _
  have hrJ:r∈J:=Finset.mem_filter.mpr ⟨hr,Relation.ReflTransGen.refl⟩
  by_contra! hex
  have hclosed:∀ i : ℕ, a ≤ i → i < M →
      (i∈J.biUnion R∧i+1∉J.biUnion R→¬(i∉A∧i∈B∧i+1∈A∧i+1∉B))∧
      (i∉J.biUnion R∧i+1∈J.biUnion R→¬(i∈A∧i∉B∧i+1∉A∧i+1∈B)) := by
    intro i hi hM
    constructor
    · rintro ⟨h1,h2⟩ ⟨hia,hib,hja,hjb⟩
      obtain ⟨j,hjJ,hij⟩:=Finset.mem_biUnion.mp h1
      obtain ⟨hjI,hreach⟩:=Finset.mem_filter.mp hjJ
      have hI:i+1∈I.biUnion R:=by
        by_contra hx
        exact (hex j hjI hreach i hij (i+1) hx hia hib hja hjb).1 rfl
      obtain ⟨k,hkI,hik⟩:=Finset.mem_biUnion.mp hI
      have harrow:xingRowArrow A B R j k:=⟨i,hij,i+1,hik,hia,hib,hja,hjb,Or.inl rfl⟩
      exact h2 (Finset.mem_biUnion.mpr ⟨k,Finset.mem_filter.mpr ⟨hkI,hreach.tail harrow⟩,hik⟩)
    · rintro ⟨h1,h2⟩ ⟨hia,hib,hja,hjb⟩
      obtain ⟨j,hjJ,hij⟩:=Finset.mem_biUnion.mp h2
      obtain ⟨hjI,hreach⟩:=Finset.mem_filter.mp hjJ
      have hI:i∈I.biUnion R:=by
        by_contra hx
        exact (hex j hjI hreach (i+1) hij i hx hja hjb hia hib).2 rfl
      obtain ⟨k,hkI,hik⟩:=Finset.mem_biUnion.mp hI
      have harrow:xingRowArrow A B R j k:=⟨i+1,hij,i,hik,hja,hjb,hia,hib,Or.inr rfl⟩
      exact h1 (Finset.mem_biUnion.mpr ⟨k,Finset.mem_filter.mpr ⟨hkI,hreach.tail harrow⟩,hik⟩)
  obtain ⟨n,hn,hne⟩:=hchange
  exact hne (xing_directed_closed_row_component A B a M J R hA hB hAb hBb 
    (fun i hi j hj' hne=>hd i (hj hi) j (hj hj') hne) (fun i hi=>hm i (hj hi)) hclosed hmin r hrJ n hn)
#print axioms xing_directed_exit
end
end Erdos287
