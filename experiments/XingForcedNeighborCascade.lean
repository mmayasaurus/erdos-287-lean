import XingForbiddenCascade
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- Every hole in the surviving domain forces both adjacent interior
positions. Appending these pins provides a sound geometry layer for
a subsequent arithmetic rule, even when short rows are disjoint. -/
def xingForcedNeighbors (U:Finset ℕ) (a b:ℕ):Finset ℕ :=
    ((Finset.Icc a b\U).biUnion fun n=>({n-1,n+1}:Finset ℕ))∩Finset.Icc a b

theorem xing_forced_neighbors_selected (A U:Finset ℕ) (a b:ℕ)
    (hA:A⊆U) (hg:gapSafe A a b):
    xingForcedNeighbors U a b⊆A := by
  intro n hn
  obtain ⟨hn',hi⟩:=Finset.mem_inter.mp hn
  obtain ⟨m,hm,hnm⟩:=Finset.mem_biUnion.mp hn'
  have hmA:m∉A:=fun h=>(Finset.mem_sdiff.mp hm).2 (hA h)
  have hnI:=Finset.mem_Icc.mp hi
  have hmI:=Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1
  have ha:m≠a:=fun h=>hmA (h.symm ▸ hg.1)
  have hb:m≠b:=fun h=>hmA (h.symm ▸ hg.2.1)
  rcases Finset.mem_insert.mp hnm with h|h
  · have hh: n+1=m:=by omega
    exact (hg.2.2 n hnI.1 (by omega)).resolve_right (by rwa [hh])
  · have hh:n=m+1:=Finset.mem_singleton.mp h
    exact hh.symm ▸ (hg.2.2 m hmI.1 (by omega)).resolve_left hmA

theorem xing_cascade_geometry_sound (A U:Finset ℕ) (a M Y J t:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hJM:J≤M)
    (hA:A⊆Finset.Icc a M) (hAU:A⊆U) (hg:gapSafe A a M)
    (hp:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    let V:=(fun V=>xingCascadeStep V M Y J)^[t] U
    xingForcedNeighbors V a M⊆A ∧ A⊆V := by
  dsimp
  have hsub:=xing_cascade_sound A U a M Y J t ha hY0 hY hJM hA hAU hp
  exact ⟨xing_forced_neighbors_selected A _ a M hsub hg,hsub⟩

#print axioms xing_forced_neighbors_selected
#print axioms xing_cascade_geometry_sound
end
end Erdos287
