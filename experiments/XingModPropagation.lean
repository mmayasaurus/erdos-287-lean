import XingPinnedModDP
import XingTopPinnedExclusion
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def xingModCanReject (P U:Finset ℕ) (Y M J:ℕ):Prop:=
  ∃ p e K:ℕ,p.Prime∧0<e∧Y<p^e∧p^e≤M∧0<K∧K≤J∧M/p^e≤K∧K<p∧
  let I:=Finset.Icc 1 (M/p^e)
  let F:=I.filter fun j=>p^e*j∈P
  let V:=I.filter fun j=>p^e*j∈U
  let D:=Nat.lcmUpto K
  (p-(∑ j∈F,D/j)%p)%p∉xingTopModDP p (fun j=>D/j) ((V\F).sort (·≤·))

noncomputable def xingModPropagate (P U:Finset ℕ) (a Y M J:ℕ):Finset ℕ×Finset ℕ :=
  let V:=U.filter fun n=>¬xingModCanReject (insert n P) U Y M J
  let Q:=P∪(V.filter fun n=>xingModCanReject P (U.erase n) Y M J)
  (Q∪xingForcedNeighbors V a M,V)

/-- A simultaneous round of arithmetic pins, omissions, and
adjacent-hole geometry is sound for every compatible mask. -/
theorem xing_mod_can_reject_sound (A P U:Finset ℕ) (a Y M J:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hJM:J≤M)
    (hA:∀ m∈A,a≤m∧m≤M) (hAU:A⊆U) (hPA:P⊆A)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ m∈A,Nat.lcmUpto M/m):
    ¬xingModCanReject P U Y M J := by
  rintro ⟨p,e,K,hp,he,hy,hm,hK,hKJ,hj,hjp,hbad⟩
  exact hbad (xing_pinned_mod_dp A U P a Y M p e K ha hY0 hY hp he hy hm hj hjp (hKJ.trans hJM) hA hAU hPA hpass)

theorem xing_mod_propagate_sound (A P U:Finset ℕ) (a Y M J:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hJM:J≤M)
    (hA:∀ m∈A,a≤m∧m≤M) (hAU:A⊆U) (hPA:P⊆A) (hg:gapSafe A a M)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ m∈A,Nat.lcmUpto M/m):
    let R:=xingModPropagate P U a Y M J
    R.1⊆A∧A⊆R.2 := by
  dsimp [xingModPropagate]
  let V:=U.filter fun n=>¬xingModCanReject (insert n P) U Y M J
  have hV:A⊆V:=by
    intro n hn
    exact Finset.mem_filter.mpr ⟨hAU hn,xing_mod_can_reject_sound A (insert n P) U a Y M J ha hY0 hY hJM hA hAU
      (Finset.insert_subset_iff.mpr ⟨hn,hPA⟩) hpass⟩
  refine ⟨Finset.union_subset (Finset.union_subset hPA ?_) (xing_forced_neighbors_selected A V a M hV hg),hV⟩
  intro n hn
  have hbad: xingModCanReject P (U.erase n) Y M J:=(Finset.mem_filter.mp hn).2
  by_contra hnA
  have hAU':A⊆U.erase n:=fun m hm=>Finset.mem_erase.mpr ⟨fun h=>hnA (h ▸ hm),hAU hm⟩
  exact xing_mod_can_reject_sound A P (U.erase n) a Y M J ha hY0 hY hJM hA hAU' hPA hpass hbad

theorem xing_mod_propagate_iterate_sound (A P U:Finset ℕ) (a Y M J t:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hJM:J≤M)
    (hA:∀ m∈A,a≤m∧m≤M) (hAU:A⊆U) (hPA:P⊆A) (hg:gapSafe A a M)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ m∈A,Nat.lcmUpto M/m):
    let R:=(fun V:Finset ℕ×Finset ℕ=>xingModPropagate V.1 V.2 a Y M J)^[t] (P,U)
    R.1⊆A∧A⊆R.2 := by
  induction t with
  | zero=>exact ⟨hPA,hAU⟩
  | succ t ih=>
    dsimp only
    rw [Function.iterate_succ_apply']
    exact xing_mod_propagate_sound A _ _ a Y M J ha hY0 hY hJM hA ih.2 ih.1 hg hpass

#print axioms xing_mod_can_reject_sound
#print axioms xing_mod_propagate_sound
#print axioms xing_mod_propagate_iterate_sound
end Erdos287
