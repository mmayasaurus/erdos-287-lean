import JointCutoffExistence
open scoped BigOperators
namespace Erdos287

theorem joint_sweep_finish_budget (P I F:Finset ℕ) (h k:ℕ→ℕ) (a M:ℕ)
    (hI:I=Finset.Icc a M) (ha:a≤M) (hFI:F⊆I)
    (hs:jointSweepState P I F h a M k) (hk:∀ p∈P,k p=0) :
    ∃ A⊆I,gapSafe A a M ∧
      (∀ p∈P,p^Nat.log p M∣∑ n∈A,Nat.lcmUpto M/n) ∧
      (I\A).card≤F.card+∑ p∈P,(h p-1) := by
  classical
  obtain ⟨_,_,G,f,hGI,_,hsep,haF,hMF,hGf,hinj,hpass⟩:=hs
  let A:=I\(F∪G)
  have hsub:G.image f⊆processedLayerSet P h k:=by
    intro n hn
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hn
    exact (hGf m hm).1
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj,processed_layer_card_eq] at hc
  have hc':G.card≤∑ p∈P,(h p-1):=by
    apply hc.trans
    apply Finset.sum_le_sum
    intro p hp
    rw [hk p hp,Nat.card_Ioo]
    omega
  refine ⟨A,Finset.sdiff_subset,?_,?_,?_⟩
  · refine ⟨Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨le_rfl,ha⟩,haF⟩,
      Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨ha,le_rfl⟩,hMF⟩,?_⟩
    intro n hn hm
    by_cases hh:n∈F∪G
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hsep n hh⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨hn,hm.le⟩,hh⟩)
  · intro p hp
    simpa [A,hk p hp] using hpass p hp
  · have he:I\A=F∪G:=by
      ext n
      simp [A]
      intro hh
      rcases hh with hf|hg
      · exact hFI hf
      · exact hGI hg
    rw [he]
    exact (Finset.card_union_le F G).trans (Nat.add_le_add_left hc' _)

theorem joint_fixed_prime_sparse_feasibility (P:Finset ℕ) (h:ℕ→ℕ) (a M K:ℕ)
    (ha:0<a) (hwide:2*a<M)
    (hP:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M ∧ M≤K*p^h p ∧
      ∀ j<h p,K*p^j<M)
    (hK:K=(64*(∏ p∈P,p)*P.card)^2)
    (hMK:16*P.card*K*(∏ p∈P,p)≤M) :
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
      (fun k state p hp hkp hmax=>joint_sweep_step P I F h k a M K rfl ha hwide hP hK hMK hF state p hp hkp hmax)
    have hFI:F⊆I:=by
      intro n hn
      obtain ⟨q,hq,hnq⟩:=Finset.mem_biUnion.mp (hF hn)
      exact (Finset.mem_filter.mp hnq).1
    obtain ⟨A,hAI,hgap,hint,hcard⟩:=joint_sweep_finish_budget P I F h k a M rfl (by omega) hFI hk hzero
    have hHcard:H.card≤P.card*K:=joint_cutoff_card P a M K h ha (fun p hp=>⟨(hP p hp).1,(hP p hp).2.2.2.1⟩)
    exact ⟨A,hAI,hgap,hint,hcard.trans (Nat.add_le_add_right ((Finset.card_le_card hF).trans hHcard) _)⟩
#print axioms joint_sweep_finish_budget
#print axioms joint_fixed_prime_sparse_feasibility
end Erdos287
