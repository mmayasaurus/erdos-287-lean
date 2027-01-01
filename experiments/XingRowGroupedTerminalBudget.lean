import XingRowTerminalComponents
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Disjoint groups of short rows may have arbitrary internal
contacts. A terminal group with an actual change still needs an
outside removal. At most two groups can use the same outside site. -/
theorem xing_grouped_terminal_budget (A B:Finset ℕ) (a M:ℕ)
    (G:Finset ℕ) (I:ℕ→Finset ℕ) (R:ℕ→Finset ℕ)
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
    G.card≤2*((A\B)\G.biUnion (fun g=>(I g).biUnion R)).card := by
  let Q:=fun g=>(I g).biUnion R
  have hds:∀ g∈G,∀ h∈G,g≠h→Disjoint (Q g) (Q h):=by
    intro g hg h hh hne
    apply Finset.disjoint_left.mpr
    intro n hn h'n
    obtain ⟨i,hi,hni⟩:=Finset.mem_biUnion.mp hn
    obtain ⟨j,hj,hnj⟩:=Finset.mem_biUnion.mp h'n
    have hij:i≠j:=fun he=>Finset.disjoint_left.mp (hI g hg h hh hne) hi (he.symm ▸ hj)
    exact Finset.disjoint_left.mp (hd i (Finset.mem_biUnion.mpr ⟨g,hg,hi⟩)
      j (Finset.mem_biUnion.mpr ⟨h,hh,hj⟩) hij) hni hnj
  have hmass:∀ g∈G,(∑ n∈A∩Q g,(1:ℚ)/n)=∑ n∈B∩Q g,(1:ℚ)/n:=by
    intro g hg
    exact xing_region_disjoint_rows A B (I g) R
      (fun i hi j hj he=>hd i (Finset.mem_biUnion.mpr ⟨g,hg,hi⟩) j (Finset.mem_biUnion.mpr ⟨g,hg,hj⟩) he)
      (fun i hi=>hm i (Finset.mem_biUnion.mpr ⟨g,hg,hi⟩))
  have hch:∀ g∈G,∃ n∈Q g,¬(n∈A↔n∈B):=by
    intro g hg
    obtain ⟨i,hi,n,hn,hne⟩:=hchange g hg
    exact ⟨n,Finset.mem_biUnion.mpr ⟨i,hi,hn⟩,hne⟩
  have ht:∀ g∈G,∀ h∈G,g≠h→¬xingRowArrow A B Q g h:=by
    intro g hg h hh hne ha
    obtain ⟨x,hx,y,hy,hxa,hxb,hya,hyb,hadj⟩:=ha
    obtain ⟨i,hi,hxi⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,hyj⟩:=Finset.mem_biUnion.mp hy
    exact hterminal g hg h hh hne i hi j hj ⟨x,hxi,y,hyj,hxa,hxb,hya,hyb,hadj⟩
  exact xing_terminal_component_budget A B a M G Q hA hB hAb hBb hds hmass hmin hch ht
#print axioms xing_grouped_terminal_budget
end
end Erdos287
