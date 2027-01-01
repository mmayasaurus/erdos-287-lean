import XingRestrictedTopRowBudget
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- One sound domain-reduction pass. A whole maximal power row
can be discarded if only a small total possible weight survives. -/
noncomputable def xingCascadeStep (U:Finset ℕ) (M Y J:ℕ):Finset ℕ :=
  U.filter fun n=>¬∃ p e K:ℕ,p.Prime∧0<e∧Y<p^e∧p^e≤M∧0<K∧K≤J∧M/p^e≤K∧K<p∧
    (∑ j∈(Finset.Icc 1 K).filter (fun j=>p^e*j∈U),Nat.lcmUpto K/j)<p∧p^e∣n

theorem xing_cascade_step_sound (A U:Finset ℕ) (a M Y J:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hJM:J≤M)
    (hA:A⊆Finset.Icc a M) (hAU:A⊆U)
    (hp:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    A⊆xingCascadeStep U M Y J := by
  intro n hn
  refine Finset.mem_filter.mpr ⟨hAU hn,?_⟩
  rintro ⟨p,e,K,hpr,he,hy,hm,hK,hKJ,hj,hjp,hsmall,hd⟩
  exact xing_restricted_top_row_budget A U a Y M p e K ha hY0 hY hpr he hy hm hj hjp
    (hKJ.trans hJM) (fun n hn=>Finset.mem_Icc.mp (hA hn)) hAU hsmall hp n hn hd

theorem xing_cascade_sound (A U:Finset ℕ) (a M Y J t:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hJM:J≤M)
    (hA:A⊆Finset.Icc a M) (hAU:A⊆U)
    (hp:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    A⊆(fun V=>xingCascadeStep V M Y J)^[t] U := by
  induction t with
  | zero=>exact hAU
  | succ t ih=>
    rw [Function.iterate_succ_apply']
    exact xing_cascade_step_sound A _ a M Y J ha hY0 hY hJM hA ih hp

theorem xing_cascade_step_shrinks (U:Finset ℕ) (M Y J:ℕ):
    xingCascadeStep U M Y J⊆U:=Finset.filter_subset _ _

#print axioms xing_cascade_step_sound
#print axioms xing_cascade_sound
end Erdos287
