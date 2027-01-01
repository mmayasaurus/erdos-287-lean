import XingModExecutable
open scoped BigOperators
namespace Erdos287

def xingForcedNeighborsExec (U:Finset ℕ) (a b:ℕ):Finset ℕ :=
  ((Finset.Icc a b\U).biUnion fun n=>({n-1,n+1}:Finset ℕ))∩Finset.Icc a b

def xingModPropagateExec (P U:Finset ℕ) (a Y M J:ℕ):Finset ℕ×Finset ℕ :=
  let V:=U.filter fun n=>!(xingModRejectBool (insert n P) U Y M J)
  let Q:=P∪(V.filter fun n=>xingModRejectBool P (U.erase n) Y M J)
  (Q∪xingForcedNeighborsExec V a M,V)

theorem xing_executable_propagate_sound (A P U:Finset ℕ) (a Y M J:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hJM:J≤M)
    (hA:∀ m∈A,a≤m∧m≤M) (hAU:A⊆U) (hPA:P⊆A) (hg:gapSafe A a M)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ m∈A,Nat.lcmUpto M/m):
    let R:=xingModPropagateExec P U a Y M J
    R.1⊆A∧A⊆R.2 := by
  dsimp [xingModPropagateExec]
  let V:=U.filter fun n=>!(xingModRejectBool (insert n P) U Y M J)
  have hV:A⊆V:=by
    intro n hn
    have hpu:insert n P⊆U:=Finset.insert_subset_iff.mpr ⟨hAU hn,hPA.trans hAU⟩
    have hbad:¬xingModRejectBool (insert n P) U Y M J=true:=fun he=>
      xing_mod_can_reject_sound A (insert n P) U a Y M J ha hY0 hY hJM hA hAU
        (Finset.insert_subset_iff.mpr ⟨hn,hPA⟩) hpass ((xing_mod_reject_bool_iff _ _ _ _ _ hpu).mp he)
    exact Finset.mem_filter.mpr ⟨hAU hn,by simpa using hbad⟩
  have hgeo:xingForcedNeighborsExec V a M⊆A:=by
    classical
    have he:xingForcedNeighborsExec V a M=xingForcedNeighbors V a M:=by
      ext n
      simp [xingForcedNeighborsExec,xingForcedNeighbors]
    rw [he]
    exact xing_forced_neighbors_selected A V a M hV hg
  refine ⟨Finset.union_subset (Finset.union_subset hPA ?_) hgeo,hV⟩
  intro n hn
  have he:xingModRejectBool P (U.erase n) Y M J=true:=(Finset.mem_filter.mp hn).2
  by_contra hnA
  have hAU':A⊆U.erase n:=fun m hm=>Finset.mem_erase.mpr ⟨fun h=>hnA (h ▸ hm),hAU hm⟩
  have hPU':P⊆U.erase n:=hPA.trans hAU'
  exact xing_mod_can_reject_sound A P (U.erase n) a Y M J ha hY0 hY hJM hA hAU' hPA hpass
    ((xing_mod_reject_bool_iff _ _ _ _ _ hPU').mp he)

#print axioms xing_executable_propagate_sound
end Erdos287
