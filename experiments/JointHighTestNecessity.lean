import JointHighSupportBudget
open scoped BigOperators
namespace Erdos287

/-- Any jointly integral gap-safe mask yields a passing bounded
high-support mask, for any selection of cutoffs. This is the
necessity half of the proposed joint-scale reduction. -/
theorem joint_high_test_necessary (A I P:Finset ℕ) (M a:ℕ) (h:ℕ→ℕ)
    (hI:I=Finset.Icc a M) (ha:0<a) (hA:A⊆I) (hg:gapSafe A a M)
    (hp:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M)
    (hpass:∀ p∈P,p^Nat.log p M∣∑ n∈A,Nat.lcmUpto M/n) :
    let H:=highCarrierSupport I P (fun p=>p^h p)
    ∃ F⊆H, a∉F ∧ M∉F ∧ (∀ n∈F,n+1∉F) ∧
      ∀ p∈P,p^(Nat.log p M-h p+1)∣∑ n∈H\F,Nat.lcmUpto M/n := by
  classical
  let H:=highCarrierSupport I P (fun p=>p^h p)
  let F:=H\A
  have hHI:H⊆I:=by
    intro n hn
    obtain ⟨p,hp,hnp⟩:=Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hnp).1
  refine ⟨F,Finset.sdiff_subset,?_,?_,?_,?_⟩
  · exact fun h=>(Finset.mem_sdiff.mp h).2 hg.1
  · exact fun h=>(Finset.mem_sdiff.mp h).2 hg.2.1
  · intro n hn hm
    have hnI:=hHI (Finset.mem_sdiff.mp hn).1
    have hmI:=hHI (Finset.mem_sdiff.mp hm).1
    rw [hI] at hnI hmI
    have h1:=Finset.mem_Icc.mp hnI
    have h2:=Finset.mem_Icc.mp hmI
    exact (hg.2.2 n h1.1 (by omega)).elim (Finset.mem_sdiff.mp hn).2 (Finset.mem_sdiff.mp hm).2
  · intro p hp'
    obtain ⟨hprime,hh1,hhe⟩:=hp p hp'
    let D:=Nat.lcmUpto M
    let E:=Nat.log p M-h p+1
    have hdiv:p^E∣∑ n∈A,D/n:=dvd_trans (pow_dvd_pow p (by omega)) (hpass p hp')
    have hzero:p^E∣∑ n∈A\H,D/n:=by
      apply Finset.dvd_sum
      intro n hn
      obtain ⟨hnA,hnH⟩:=Finset.mem_sdiff.mp hn
      have hnI:=hA hnA
      rw [hI] at hnI
      obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hnI
      have hn0:0<n:=ha.trans_le hl
      have hnd:n∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hn0,hu⟩)
      have hD:0<D/n:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hnd) hn0
      have hv:=actual_prime_weight_factorization M p n hprime ⟨hn0,hu⟩
      change (D/n).factorization p+n.factorization p=Nat.log p M at hv
      have hv':n.factorization p<h p:=by
        by_contra! hbad
        have hh: p^h p∣n:=(hprime.pow_dvd_iff_le_factorization hn0.ne').mpr hbad
        exact hnH (Finset.mem_biUnion.mpr ⟨p,hp',Finset.mem_filter.mpr ⟨hA hnA,hh⟩⟩)
      exact (hprime.pow_dvd_iff_le_factorization hD.ne').mpr (by omega)
    have heq:H\F=A∩H:=by ext n;simp [F];tauto
    have hs:=Finset.sum_sdiff (f:=fun n=>D/n) (show A∩H⊆A from Finset.inter_subset_left)
    have hreplace:A\(A∩H)=A\H:=by ext n;simp
    rw [hreplace] at hs
    rw [←hs] at hdiv
    rw [heq]
    exact (Nat.dvd_add_iff_right hzero).mpr hdiv
#print axioms joint_high_test_necessary
end Erdos287
