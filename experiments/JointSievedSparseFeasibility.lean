import JointSweepMassBudget
import JointSievedSweepStep
open scoped BigOperators
namespace Erdos287

theorem joint_sieved_sparse_feasibility (P:Finset ℕ) (h:ℕ→ℕ) (a M K A:ℕ)
    (ha:0<a) (hwide:2*a<M)
    (hP:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M ∧ M≤K*p^h p ∧
      ∀ j<h p,K*p^j<M)
    (hA:∀ p∈P,4*p*P.card≤A)
    (hK:(64*A*P.card)^2≤K) (hKexp:16*A*2^P.card≤K)
    (hMK:16*P.card*K*A≤M) :
    let I:=Finset.Icc a M
    let H:=highCarrierSupport I P (fun p=>p^h p)
    (∃ A⊆I,gapSafe A a M ∧
      (∀ p∈P,p^Nat.log p M∣∑ n∈A,Nat.lcmUpto M/n) ∧
      (I\A).card≤P.card*K+∑ p∈P,(h p-1)) ↔
    (∃ F⊆H,a∉F ∧ M∉F ∧ separatedHoles F ∧
      ∀ p∈P,p^(Nat.log p M-h p+1)∣∑ n∈H\F,Nat.lcmUpto M/n) := by
  classical
  dsimp only
  let I:=Finset.Icc a M
  let H:=highCarrierSupport I P (fun p=>p^h p)
  constructor
  · rintro ⟨A,hA,hgap,hpass,_⟩
    exact joint_high_test_necessary A I P M a h rfl ha hA hgap
      (fun p hp=>⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.1⟩) hpass
  · rintro ⟨F,hF,haF,hMF,hsep,hpass⟩
    obtain ⟨_,hstart⟩:=joint_high_mask_start I H F P M a h rfl ha (by omega) rfl hF hsep haF hMF
      (fun p hp=>⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.1⟩) hpass
    have hpass':∀ p∈P,p^(Nat.log p M-(h p-1))∣∑ n∈I\F,Nat.lcmUpto M/n:=by
      intro p hp
      have he:Nat.log p M-(h p-1)=Nat.log p M-h p+1:=by have hh:=hP p hp;omega
      rw [he]
      exact hstart p hp
    have hs:=joint_sweep_initial P I F h a M (fun p hp=>by have hh:=hP p hp;omega) hsep haF hMF hpass'
    obtain ⟨k,hk,hzero⟩:=maximal_layer_induction P (fun p=>h p-1) (jointSweepState P I F h a M) hs
      (fun k state p hp hkp hmax=>joint_sieved_sweep_step P I F h k a M K A rfl ha hwide hP hA hK hKexp hMK hF state p hp hkp hmax)
    have hFI:F⊆I:=by
      intro n hn
      obtain ⟨q,hq,hnq⟩:=Finset.mem_biUnion.mp (hF hn)
      exact (Finset.mem_filter.mp hnq).1
    obtain ⟨A,hAI,hgap,hint,hcard⟩:=joint_sweep_finish_budget P I F h k a M rfl (by omega) hFI hk hzero
    have hHcard:H.card≤P.card*K:=joint_cutoff_card P a M K h ha (fun p hp=>⟨(hP p hp).1,(hP p hp).2.2.2.1⟩)
    exact ⟨A,hAI,hgap,hint,hcard.trans (Nat.add_le_add_right ((Finset.card_le_card hF).trans hHcard) _)⟩
#print axioms joint_sieved_sparse_feasibility
end Erdos287
