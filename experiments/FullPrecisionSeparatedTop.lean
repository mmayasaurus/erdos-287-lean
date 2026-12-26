import TopSeparationCutoff
import FullPrecisionSmallCore
open scoped BigOperators
namespace Erdos287

/-- The top-only separation condition suffices for simultaneous
full precision. This is the finite bridge for a possible
Diophantine estimate on adjacent large prime-power multiples. -/
theorem full_precision_separated_top (P:Finset ℕ) (a M K A:ℕ)
    (ha:0<a) (hwide:2*a<M) (hP:∀ p∈P,p.Prime) (hPne:P.Nonempty)
    (hA:∀ p∈P,4*p*P.card≤A)
    (hK:(64*A*P.card)^2≤K) (hKexp:16*A*2^P.card≤K)
    (hMK:16*P.card*K*A≤M) (hM:K*K<M) :
    ∃ h t:ℕ→ℕ,
      (∀ p∈P,h p≤t p ∧ t p≤Nat.log p M+1 ∧ M≤4*(p+2*P.card+1)*p^t p ∧ 1≤t p) ∧
      let I:=Finset.Icc a M
      let T:=highCarrierSupport I P (fun p=>p^t p)
      T.card≤∑ p∈P,4*(p+2*P.card+1) ∧
      (a∉T→M∉T→separatedHoles T→
        ∃ S⊆I,gapSafe S a M ∧ (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
          (I\S).card≤P.card*K+∑ p∈P,(h p-1)) := by
  classical
  obtain ⟨h,hh⟩:=joint_sieved_cutoff_exists P M K A hP hPne hA hK hMK
  obtain ⟨t,ht,hsep⟩:=top_separation_high_feasible P h a M K ha hwide hM
    (fun p hp=>⟨(hh p hp).1,(hh p hp).2.1,(hh p hp).2.2.1,(hh p hp).2.2.2.1⟩)
  refine ⟨h,t,fun p hp=>⟨(ht p hp).1,(ht p hp).2.1,(ht p hp).2.2,(hh p hp).2.1.trans (ht p hp).1⟩,?_,?_⟩
  · apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro p hp
    have hsub:(Finset.Icc a M).filter (fun n=>p^t p∣n)⊆highCarrierSupport (Finset.Icc a M) {p} (fun q=>q^t q):=
      fun n hn=>Finset.mem_biUnion.mpr ⟨p,by simp,hn⟩
    have hc:=joint_cutoff_card {p} a M (4*(p+2*P.card+1)) t ha
      (fun q hq=>by have he:q=p:=Finset.mem_singleton.mp hq;subst q;exact ⟨hP p hp,(ht p hp).2.2⟩)
    simp at hc
    exact (Finset.card_le_card hsub).trans hc
  · intro haT hMT hsepT
    obtain ⟨S,hS,haS,hMS,hsepS,hpass⟩:=hsep haT hMT hsepT
    let H:=highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p)
    have hr:H\(H\S)=S:=by
      ext n
      simp only [Finset.mem_sdiff]
      constructor
      · tauto
      · intro hn;exact ⟨hS hn,fun h=>h.2 hn⟩
    apply (joint_sieved_sparse_feasibility P h a M K A ha hwide hh hA hK hKexp hMK).mpr
    refine ⟨H\S,Finset.sdiff_subset,haS,hMS,hsepS,?_⟩
    intro p hp
    rw [hr,show Nat.log p M-h p+1=Nat.log p M+1-h p by have he: h p≤Nat.log p M:=(hh p hp).2.2.1;omega]
    exact hpass p hp
#print axioms full_precision_separated_top
end Erdos287
