import JointHighTestNecessity
import JointRepairSchedule
open scoped BigOperators
namespace Erdos287

/-- Restoring all low sites in a passing high mask preserves
both the initial precision and gap geometry. -/
theorem joint_high_mask_start (I H F:Finset ℕ) (P:Finset ℕ) (M a:ℕ) (h:ℕ→ℕ)
    (hI:I=Finset.Icc a M) (ha:0<a) (hab:a≤M)
    (hH:H=highCarrierSupport I P (fun p=>p^h p))
    (hF:F⊆H) (hsep:separatedHoles F) (haF:a∉F) (hMF:M∉F)
    (hp:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M)
    (hpass:∀ p∈P,p^(Nat.log p M-h p+1)∣∑ n∈H\F,Nat.lcmUpto M/n) :
    gapSafe (I\F) a M ∧
      ∀ p∈P,p^(Nat.log p M-h p+1)∣∑ n∈I\F,Nat.lcmUpto M/n := by
  classical
  have hHI:H⊆I:=by
    rw [hH]
    intro n hn
    obtain ⟨q,hq,hn⟩:=Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hn).1
  have hF':F⊆I:=hF.trans hHI
  constructor
  · refine ⟨Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨le_rfl,hab⟩,haF⟩,
      Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨hab,le_rfl⟩,hMF⟩,?_⟩
    intro n hn hm
    by_cases h:n∈F
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hsep n h⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨hn,hm.le⟩,h⟩)
  · intro p hp'
    obtain ⟨hprime,hh1,hhe⟩:=hp p hp'
    let D:=Nat.lcmUpto M
    let E:=Nat.log p M-h p+1
    have hzero:p^E∣∑ n∈I\H,D/n:=by
      apply Finset.dvd_sum
      intro n hn
      obtain ⟨hnI,hnH⟩:=Finset.mem_sdiff.mp hn
      have hh:=hnI
      rw [hI] at hh
      obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hh
      have hn0:0<n:=ha.trans_le hl
      have hnd:n∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hn0,hu⟩)
      have hD:0<D/n:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hnd) hn0
      have hv:=actual_prime_weight_factorization M p n hprime ⟨hn0,hu⟩
      change (D/n).factorization p+n.factorization p=Nat.log p M at hv
      have hv':n.factorization p<h p:=by
        by_contra! hbad
        have hh: p^h p∣n:=(hprime.pow_dvd_iff_le_factorization hn0.ne').mpr hbad
        apply hnH
        rw [hH]
        exact Finset.mem_biUnion.mpr ⟨p,hp',Finset.mem_filter.mpr ⟨hnI,hh⟩⟩
      exact (hprime.pow_dvd_iff_le_factorization hD.ne').mpr (by omega)
    have he:I\F=(I\H)∪(H\F):=by
      ext n
      simp only [Finset.mem_sdiff,Finset.mem_union]
      constructor
      · intro hn
        by_cases h:n∈H
        · exact Or.inr ⟨h,hn.2⟩
        · exact Or.inl ⟨hn.1,h⟩
      · rintro (h|h)
        · exact ⟨h.1,fun hf=>h.2 (hF hf)⟩
        · exact ⟨hHI h.1,h.2⟩
    have hd:Disjoint (I\H) (H\F):=Finset.disjoint_left.mpr (fun n hn hm=>(Finset.mem_sdiff.mp hn).2 (Finset.mem_sdiff.mp hm).1)
    rw [he,Finset.sum_union hd]
    exact dvd_add hzero (hpass p hp')
#print axioms joint_high_mask_start
end Erdos287
