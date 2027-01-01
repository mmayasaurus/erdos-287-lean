import XingExecutablePropagation
open scoped BigOperators
namespace Erdos287

theorem xing_executable_reject_5_15:
    xingModRejectBool {5,15} (Finset.Icc 5 15) 3 15 3=true := by
  apply (xing_mod_reject_bool_iff _ _ _ _ _ (by decide)).mpr
  refine ⟨5,1,3,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  dsimp
  have he:((Finset.Icc 1 3).filter (fun j=>5*j∈({5,15}:Finset ℕ)))={1,3}:=by decide
  have hv:((Finset.Icc 1 3).filter (fun j=>5*j∈Finset.Icc 5 15))={1,2,3}:=by decide
  rw [he,hv]
  have hdiff:({1,2,3} \ {1,3}:Finset ℕ)={2}:=by decide
  rw [hdiff,Finset.sort_singleton]
  decide +kernel

theorem xing_exec_reject_sound (A:Finset ℕ) (a M Y J:ℕ)
    (ha:0<a) (hY:0<Y) (hYM:Y≤M) (hJM:J≤M)
    (hA:A⊆Finset.Icc a M) (hg:gapSafe A a M)
    (hbad:xingModRejectBool {a,M} (Finset.Icc a M) Y M J=true):
    ¬Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n := by
  intro hp
  have hP:({a,M}:Finset ℕ)⊆A:=by
    intro n hn
    simp at hn
    exact hn.elim (fun h=>h.symm ▸ hg.1) (fun h=>h.symm ▸ hg.2.1)
  exact xing_mod_can_reject_sound A {a,M} (Finset.Icc a M) a Y M J ha hY hYM hJM
    (fun n hn=>Finset.mem_Icc.mp (hA hn)) hA hP hp
    ((xing_mod_reject_bool_iff _ _ _ _ _ (hP.trans hA)).mp hbad)

theorem xing_executable_5_15_excluded (A:Finset ℕ)
    (hA:A⊆Finset.Icc 5 15) (hg:gapSafe A 5 15):
    ¬Nat.lcmUpto 15/xingOddLCM 3∣∑ n∈A,Nat.lcmUpto 15/n :=
  xing_exec_reject_sound A 5 15 3 3 (by decide) (by decide) (by decide) (by decide) hA hg xing_executable_reject_5_15

#print axioms xing_executable_reject_5_15
#print axioms xing_exec_reject_sound
#print axioms xing_executable_5_15_excluded
end Erdos287
