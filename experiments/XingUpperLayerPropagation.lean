import XingUpperLayerExecutable
import XingExecIteration
open scoped BigOperators
namespace Erdos287

def xingUpperPropagate (P U:Finset ℕ) (a Y M R Hmax Wmax:ℕ):Finset ℕ×Finset ℕ :=
  let V:=U.filter fun n=>!(xingUpperRejectBool (insert n P) U Y M R Hmax Wmax)
  let Q:=P∪(V.filter fun n=>xingUpperRejectBool P (U.erase n) Y M R Hmax Wmax)
  (Q∪xingForcedNeighborsExec V a M,V)

theorem xing_upper_propagate_sound (A P U:Finset ℕ) (a Y M R Hmax Wmax:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M)
    (hA:∀ m∈A,a≤m∧m≤M) (hAU:A⊆U) (hPA:P⊆A) (hg:gapSafe A a M)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ m∈A,Nat.lcmUpto M/m):
    let V:=xingUpperPropagate P U a Y M R Hmax Wmax
    V.1⊆A∧A⊆V.2 := by
  dsimp [xingUpperPropagate]
  let V:=U.filter fun n=>!(xingUpperRejectBool (insert n P) U Y M R Hmax Wmax)
  have hV:A⊆V:=by
    intro n hn
    have hh:=xing_upper_reject_sound A U (insert n P) a Y M R Hmax Wmax ha hY0 hY hA hAU (Finset.insert_subset_iff.mpr ⟨hn,hPA⟩) hpass
    exact Finset.mem_filter.mpr ⟨hAU hn,by simp [hh]⟩
  have hgeo:xingForcedNeighborsExec V a M⊆A:=by
    classical
    have he:xingForcedNeighborsExec V a M=xingForcedNeighbors V a M:=by
      ext n
      simp [xingForcedNeighborsExec,xingForcedNeighbors]
    rw [he]
    exact xing_forced_neighbors_selected A V a M hV hg
  refine ⟨Finset.union_subset (Finset.union_subset hPA ?_) hgeo,hV⟩
  intro n hn
  have he:xingUpperRejectBool P (U.erase n) Y M R Hmax Wmax=true:=(Finset.mem_filter.mp hn).2
  by_contra hnA
  have hAU':A⊆U.erase n:=fun m hm=>Finset.mem_erase.mpr ⟨fun h=>hnA (h ▸ hm),hAU hm⟩
  have hh:=xing_upper_reject_sound A (U.erase n) P a Y M R Hmax Wmax ha hY0 hY hA hAU' hPA hpass
  rw [he] at hh
  contradiction

def xingUpperIterate (P U:Finset ℕ) (a Y M R Hmax Wmax t:ℕ):Finset ℕ×Finset ℕ :=
  (fun V:Finset ℕ×Finset ℕ=>xingUpperPropagate V.1 V.2 a Y M R Hmax Wmax)^[t] (P,U)

theorem xing_upper_iterate_sound (A P U:Finset ℕ) (a Y M R Hmax Wmax t:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M)
    (hA:∀ m∈A,a≤m∧m≤M) (hAU:A⊆U) (hPA:P⊆A) (hg:gapSafe A a M)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ m∈A,Nat.lcmUpto M/m):
    (xingUpperIterate P U a Y M R Hmax Wmax t).1⊆A∧A⊆(xingUpperIterate P U a Y M R Hmax Wmax t).2 := by
  induction t with
  | zero=>exact ⟨hPA,hAU⟩
  | succ t ih=>
    unfold xingUpperIterate at *
    rw [Function.iterate_succ_apply']
    exact xing_upper_propagate_sound A _ _ a Y M R Hmax Wmax ha hY0 hY hA ih.2 ih.1 hg hpass

#print axioms xing_upper_propagate_sound
#print axioms xing_upper_iterate_sound
end Erdos287
