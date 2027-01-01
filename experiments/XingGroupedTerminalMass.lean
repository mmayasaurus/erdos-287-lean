import XingRowComponentMassBudget
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Every terminal component costs external reciprocal mass.
The estimate holds for arbitrary internal cycles, and does not
assume the number of sites in each component is bounded. -/
theorem xing_grouped_terminal_mass (A B:Finset ℕ) (a M:ℕ)
    (G:Finset ℕ) (I:ℕ→Finset ℕ) (R:ℕ→Finset ℕ) (hM:0<M)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAb:∀ n∈A,0<n∧n≤M) (hBb:∀ n∈B,0<n∧n≤M)
    (hd:∀ i∈G.biUnion I,∀ j∈G.biUnion I,i≠j→Disjoint (R i) (R j))
    (hI:∀ g∈G,∀ h∈G,g≠h→Disjoint (I g) (I h))
    (hm:∀ i∈G.biUnion I,(∑ n∈A∩R i,(1:ℚ)/n)=∑ n∈B∩R i,(1:ℚ)/n)
    (hmin:∀ C:Finset ℕ,(∀ n∈C,0<n∧n≤M)→gapSafe C a M→
      (∑ n∈C,(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n→
      ((A\B)∪(B\A)).card≤((A\C)∪(C\A)).card)
    (hchange:∀ g∈G,∃ i∈I g,∃ n∈R i,¬(n∈A↔n∈B))
    (hterminal:∀ g∈G,∀ h∈G,g≠h→∀ i∈I g,∀ j∈I h,¬xingRowArrow A B R i j):
    (G.card:ℚ)/(2*(M:ℚ))≤∑ n∈(A\B)\G.biUnion (fun g=>(I g).biUnion R),(1:ℚ)/n := by
  have hc:=xing_grouped_terminal_budget A B a M G I R hA hB hAb hBb hd hI hm hmin hchange hterminal
  exact xing_component_external_mass G _ M hM
    (fun n hn=>hAb n (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hn).1).1) hc
#print axioms xing_grouped_terminal_mass
end
end Erdos287
