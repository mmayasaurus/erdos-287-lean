import XingExecutablePropagationFixtures
open scoped BigOperators
namespace Erdos287

def xingExecIterate (P U:Finset ℕ) (a Y M J t:ℕ):Finset ℕ×Finset ℕ :=
  (fun V:Finset ℕ×Finset ℕ=>xingModPropagateExec V.1 V.2 a Y M J)^[t] (P,U)

theorem xing_exec_iterate_sound (A P U:Finset ℕ) (a Y M J t:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hJM:J≤M)
    (hA:∀ m∈A,a≤m∧m≤M) (hAU:A⊆U) (hPA:P⊆A) (hg:gapSafe A a M)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ m∈A,Nat.lcmUpto M/m):
    (xingExecIterate P U a Y M J t).1⊆A∧A⊆(xingExecIterate P U a Y M J t).2 := by
  induction t with
  | zero=>exact ⟨hPA,hAU⟩
  | succ t ih=>
    unfold xingExecIterate at *
    rw [Function.iterate_succ_apply']
    exact xing_executable_propagate_sound A _ _ a Y M J ha hY0 hY hJM hA ih.2 ih.1 hg hpass

/-- A pin outside the surviving domain is a finite, checkable
certificate of impossibility, independent of the iteration count. -/
theorem xing_exec_conflict (A:Finset ℕ) (a Y M J t:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hJM:J≤M)
    (hA:A⊆Finset.Icc a M) (hg:gapSafe A a M)
    (hbad:¬(xingExecIterate {a,M} (Finset.Icc a M) a Y M J t).1⊆
       (xingExecIterate {a,M} (Finset.Icc a M) a Y M J t).2):
    ¬Nat.lcmUpto M/xingOddLCM Y∣∑ m∈A,Nat.lcmUpto M/m := by
  intro hp
  have hP:({a,M}:Finset ℕ)⊆A:=by
    intro n hn
    simp at hn
    exact hn.elim (fun h=>h.symm ▸ hg.1) (fun h=>h.symm ▸ hg.2.1)
  obtain ⟨hPA,hAU⟩:=xing_exec_iterate_sound A {a,M} (Finset.Icc a M) a Y M J t ha hY0 hY hJM
    (fun n hn=>Finset.mem_Icc.mp (hA hn)) hA hP hg hp
  exact hbad (hPA.trans hAU)

#print axioms xing_exec_iterate_sound
#print axioms xing_exec_conflict
end Erdos287
