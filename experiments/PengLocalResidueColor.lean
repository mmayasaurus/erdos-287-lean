import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
namespace Erdos287

/-- Generalize Peng's dyadic color barrier. For any prime p, labels
in the same valuation layer with the same normalized residue cannot
be joined by a difference-divisibility edge. -/
theorem peng_same_local_color_forbids_edge (p a b:ℕ) (hp:p.Prime)
    (ha:0<a) (hab:a<b) (hval:a.factorization p=b.factorization p)
    (hres:a/(p^(a.factorization p))%p=b/(p^(b.factorization p))%p) :
    ¬b-a∣a := by
  intro hd
  let k:=a.factorization p
  have hb:0<b:=by omega
  have haD:p^k∣a:=(hp.pow_dvd_iff_le_factorization ha.ne').mpr le_rfl
  have hbD:p^k∣b:=(hp.pow_dvd_iff_le_factorization hb.ne').mpr (by simp [k,hval])
  have haeq:a=p^k*(a/p^k):=(Nat.mul_div_cancel' haD).symm
  have hbeq:b=p^k*(b/p^k):=(Nat.mul_div_cancel' hbD).symm
  have hr:a/p^k%p=b/p^k%p:=by simpa [k,hval] using hres
  have hsub:p∣b/p^k-a/p^k:=Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hr.symm)
  have hdiff:p^(k+1)∣b-a:=by
    calc
      _ ∣ p^k*(b/p^k-a/p^k) := by rw [pow_succ]; exact Nat.mul_dvd_mul_left _ hsub
      _ = b-a := by rw [Nat.mul_sub_left_distrib,←haeq,←hbeq]
  have hh: p^(k+1)∣a:=dvd_trans hdiff hd
  have hk: k+1≤k:=(hp.pow_dvd_iff_le_factorization ha.ne').mp hh
  omega

#print axioms peng_same_local_color_forbids_edge
end Erdos287

namespace Erdos287
/-- The local colors give an exact bound on the size of any clique
of Peng labels, using an arbitrary prime instead of only 2. -/
theorem peng_local_clique_budget (p H:ℕ) (hp:p.Prime) (A:Finset ℕ)
    (hpos:∀ a∈A,0<a) (hmax:∀ a∈A,a≤H)
    (hd:∀ a∈A,∀ b∈A,a<b→b-a∣a) :
    A.card≤(Nat.log p H+1)*(p-1) := by
  classical
  let f:ℕ→ℕ×ℕ:=fun a=>(a.factorization p,a/p^(a.factorization p)%p)
  have hinj:Set.InjOn f (↑A:Set ℕ):=by
    intro a ha b hb hh
    have hv:=congrArg Prod.fst hh
    have hr:=congrArg Prod.snd hh
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact peng_same_local_color_forbids_edge p a b hp (hpos a ha) h hv hr (hd a ha b hb h)
    · exact peng_same_local_color_forbids_edge p b a hp (hpos b hb) h hv.symm hr.symm (hd b hb a ha h)
  have hsub:A.image f⊆(Finset.range (Nat.log p H+1)).product (Finset.Ico 1 p):=by
    intro y hy
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hy
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_log_of_pow_le hp.one_lt
      exact (Nat.le_of_dvd (hpos a ha) ((hp.pow_dvd_iff_le_factorization (hpos a ha).ne').mpr le_rfl)).trans (hmax a ha)
    · apply Finset.mem_Ico.mpr
      have hn: ¬p∣a/p^(a.factorization p):=Nat.not_dvd_ordCompl hp (hpos a ha).ne'
      have hne:a/p^(a.factorization p)%p≠0:=fun h=>hn (Nat.dvd_of_mod_eq_zero h)
      exact ⟨Nat.one_le_iff_ne_zero.mpr hne,Nat.mod_lt _ hp.pos⟩
  rw [←Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (by simp)

#print axioms peng_local_clique_budget
end Erdos287

namespace Erdos287
/-- Even if labels repeat local colors inside a group, each color
can occur in at most one group in a complete cross-group template.
Consequently the total number of occupied colors across all groups
is bounded by the same prime-local budget. -/
theorem peng_group_color_budget {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (A:ι→Finset ℕ) (p H:ℕ) (hp:p.Prime)
    (hpos:∀ i∈I,∀ a∈A i,0<a)
    (hmax:∀ i∈I,∀ a∈A i,a≤H)
    (hne:∀ i∈I,∀ j∈I,i≠j→∀ a∈A i,∀ b∈A j,a≠b)
    (hd:∀ i∈I,∀ j∈I,i≠j→∀ a∈A i,∀ b∈A j,a<b→b-a∣a) :
    ∑ i∈I,((A i).image (fun a=>(a.factorization p,a/p^(a.factorization p)%p))).card
      ≤ (Nat.log p H+1)*(p-1) := by
  classical
  let f:ℕ→ℕ×ℕ:=fun a=>(a.factorization p,a/p^(a.factorization p)%p)
  let C:ι→Finset (ℕ×ℕ):=fun i=>(A i).image f
  have hjoint:(I.biUnion C)⊆(Finset.range (Nat.log p H+1)).product (Finset.Ico 1 p):=by
    intro y hy
    obtain ⟨i,hi,hy⟩:=Finset.mem_biUnion.mp hy
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hy
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_log_of_pow_le hp.one_lt
      exact (Nat.le_of_dvd (hpos i hi a ha) ((hp.pow_dvd_iff_le_factorization (hpos i hi a ha).ne').mpr le_rfl)).trans (hmax i hi a ha)
    · apply Finset.mem_Ico.mpr
      have hn: ¬p∣a/p^(a.factorization p):=Nat.not_dvd_ordCompl hp (hpos i hi a ha).ne'
      have hne:a/p^(a.factorization p)%p≠0:=fun h=>hn (Nat.dvd_of_mod_eq_zero h)
      exact ⟨Nat.one_le_iff_ne_zero.mpr hne,Nat.mod_lt _ hp.pos⟩
  have hdis:(↑I:Set ι).PairwiseDisjoint C:=by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨b,hb,he⟩:=Finset.mem_image.mp hz'
    have hv:=congrArg Prod.fst he
    have hr:=congrArg Prod.snd he
    rcases lt_or_gt_of_ne (hne i hi j hj hij a ha b hb) with hh|hh
    · exact peng_same_local_color_forbids_edge p a b hp (hpos i hi a ha) hh hv.symm hr.symm (hd i hi j hj hij a ha b hb hh)
    · exact peng_same_local_color_forbids_edge p b a hp (hpos j hj b hb) hh hv hr (hd j hj i hi hij.symm b hb a ha hh)
  change ∑ i∈I,(C i).card≤_
  rw [←Finset.card_biUnion hdis]
  exact (Finset.card_le_card hjoint).trans (by simp)

#print axioms peng_group_color_budget
end Erdos287
