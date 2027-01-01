import XingExternalAvailableCap
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Conditional exact-target exclusion: the sum of the starting mass
and maximum correction pool, less the terminal component cost,
must reach one for any feasible minimal repair. -/
theorem xing_terminal_target_cap (A B P:Finset ℕ) (a M:ℕ)
    (G:Finset ℕ) (I:ℕ→Finset ℕ) (R:ℕ→Finset ℕ) (hM:0<M) (ha:0<a)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAb:∀ n∈A,0<n∧n≤M) (hBb:∀ n∈B,a≤n∧n≤M)
    (hd:∀ i∈G.biUnion I,∀ j∈G.biUnion I,i≠j→Disjoint (R i) (R j))
    (hI:∀ g∈G,∀ h∈G,g≠h→Disjoint (I g) (I h))
    (hm:∀ i∈G.biUnion I,(∑ n∈A∩R i,(1:ℚ)/n)=∑ n∈B∩R i,(1:ℚ)/n)
    (hmin:∀ C:Finset ℕ,(∀ n∈C,0<n∧n≤M)→gapSafe C a M→
      (∑ n∈C,(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n→
      ((A\B)∪(B\A)).card≤((A\C)∪(C\A)).card)
    (hchange:∀ g∈G,∃ i∈I g,∃ n∈R i,¬(n∈A↔n∈B))
    (hterminal:∀ g∈G,∀ h∈G,g≠h→∀ i∈I g,∀ j∈I h,¬xingRowArrow A B R i j)
    (hpool:(B\A)\G.biUnion (fun g=>(I g).biUnion R)⊆P)
    (hsum:(∑ n∈A,(1:ℚ)/n)+(P.card:ℚ)/a-(G.card:ℚ)/(2*(M:ℚ))<1):
    (∑ n∈B,(1:ℚ)/n)≠1 := by
  let Q:=fun g=>(I g).biUnion R
  let V:=G.biUnion Q
  have hbd:∀ n∈B,0<n∧n≤M:=fun n hn=>⟨ha.trans_le (hBb n hn).1,(hBb n hn).2⟩
  have hc:=xing_grouped_terminal_budget A B a M G I R hA hB hAb hbd hd hI hm hmin hchange hterminal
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
  have hmV:=xing_region_disjoint_rows A B G Q hds hmass
  have hcap:=xing_external_available_cap A B V P G a M hM ha hAb (fun n hn=>(hBb n hn).1) hmV hc hpool
  linarith
#print axioms xing_terminal_target_cap
end
end Erdos287
