import XingModPropagationFixedPoint
open scoped BigOperators
namespace Erdos287
open Classical

/-- Along a compatible run with N undecided sites initially,
within N+1 rounds some state is fixed. This is a bound on the
propagation routine, not a completeness theorem. -/
theorem xing_mod_propagation_fixed_within (A P U:Finset ℕ) (a Y M J:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hJM:J≤M)
    (hA:∀ m∈A,a≤m∧m≤M) (hAU:A⊆U) (hPA:P⊆A) (hg:gapSafe A a M)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ m∈A,Nat.lcmUpto M/m):
    ∃ t≤(U\P).card,
      let R:=(fun V:Finset ℕ×Finset ℕ=>xingModPropagate V.1 V.2 a Y M J)^[t] (P,U)
      xingModPropagate R.1 R.2 a Y M J=R := by
  let f:=fun V:Finset ℕ×Finset ℕ=>xingModPropagate V.1 V.2 a Y M J
  let R:=fun t=>f^[t] (P,U)
  have hs:∀ t,(R t).1⊆A∧A⊆(R t).2:=fun t=>xing_mod_propagate_iterate_sound A P U a Y M J t ha hY0 hY hJM hA hAU hPA hg hpass
  by_contra! hnone
  have hd:∀ t≤(U\P).card+1,t+((R t).2\(R t).1).card≤(U\P).card:=by
    intro t ht
    induction t with
    | zero=>simp [R]
    | succ t ih=>
      have hstep:f (R t)=R (t+1):=by simp [R,Function.iterate_succ_apply']
      have hne:f (R t)≠R t:=hnone t (by omega)
      have hprog:=xing_mod_propagate_progress (R t).1 (R t).2 a Y M J
        ((hs t).1.trans (hs t).2) (by change (f (R t)).1⊆(f (R t)).2;rw [hstep];exact (hs (t+1)).1.trans (hs (t+1)).2) hne
      change ((f (R t)).2\(f (R t)).1).card<((R t).2\(R t).1).card at hprog
      rw [hstep] at hprog
      have hh:=ih (by omega)
      omega
  have hh:=hd ((U\P).card+1) le_rfl
  omega

#print axioms xing_mod_propagation_fixed_within
end Erdos287
