import ProtectedSweepCompletion
open scoped BigOperators
namespace Erdos287

/-- An arbitrary extra baseline omission subset on an independent
safe set does not affect the high arithmetic or block the shared
repair pool. All such masks are completed by the same theorem. -/
theorem baseline_protected_completion (P I F0 R U E:Finset ℕ) (h:ℕ→ℕ) (a M:ℕ)
    (Pool:ℕ→ℕ→ℕ→Finset ℕ)
    (hI:I=Finset.Icc a M) (ha:0<a) (hwide:2*a<M)
    (hP:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M)
    (hFR:Disjoint F0 R) (hFI:F0⊆I) (hsep:separatedHoles F0) (haF:a∉F0) (hMF:M∉F0)
    (hpass:∀ p∈P,p^(Nat.log p M-(h p-1))∣∑ n∈I\F0,Nat.lcmUpto M/n)
    (hU:U⊆I\F0) (haU:a∉U) (hMU:M∉U) (hsepU:separatedHoles U)
    (hU0:∀ n∈U,n-1∉F0 ∧ n+1∉F0 ∧ n∉R ∧ n-1∉R ∧ n+1∉R)
    (hUw:∀ p∈P,∀ n∈U,p^(Nat.log p M-(h p-1))∣Nat.lcmUpto M/n)
    (hE:E⊆U)
    (hpool:∀ p∈P,∀ (j:ℕ), (0 < j) → (j < h p) →∀ (r:ℕ), (0 < r) → (r < p) →
        2*(∑ p∈P,(h p-1))<(Pool p j r).card ∧
        ∀ n∈Pool p j r,a<n ∧ n<M ∧ n∈R ∧ n-1∉F0 ∧ n+1∉F0 ∧
          (∀ q∈P,q≠p→¬q∣n) ∧ ∃ c:ℕ,n=p^j*c ∧ c%p=r) :
    ∃ S⊆I\(F0∪E),gapSafe S a M ∧
      (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
      ((I\(F0∪E))\S).card≤∑ p∈P,(h p-1) := by
  classical
  let F:=F0∪E
  have hFR':Disjoint F R:=by
    apply Finset.disjoint_left.mpr
    intro n hn hnR
    rcases Finset.mem_union.mp hn with hf|he
    · exact Finset.disjoint_left.mp hFR hf hnR
    · exact (hU0 n (hE he)).2.2.1 hnR
  have hFI':F⊆I:=Finset.union_subset hFI (hE.trans (hU.trans Finset.sdiff_subset))
  have hsep':separatedHoles F:=by
    intro n hn hn'
    rcases Finset.mem_union.mp hn with hf|he
    · rcases Finset.mem_union.mp hn' with hf'|he'
      · exact hsep n hf hf'
      · have h:= (hU0 (n+1) (hE he')).1
        rw [Nat.add_sub_cancel] at h
        exact h hf
    · rcases Finset.mem_union.mp hn' with hf'|he'
      · exact (hU0 n (hE he)).2.1 hf'
      · exact hsepU n (hE he) (hE he')
  have haF':a∉F:=by simp [F,haF,show a∉E from fun h=>haU (hE h)]
  have hMF':M∉F:=by simp [F,hMF,show M∉E from fun h=>hMU (hE h)]
  have hpass':∀ p∈P,p^(Nat.log p M-(h p-1))∣∑ n∈I\F,Nat.lcmUpto M/n:=by
    intro p hp
    have hs:=Finset.sum_sdiff (f:=fun n=>Nat.lcmUpto M/n) (hE.trans hU)
    have he:(I\F0)\E=I\F:=by ext n;simp [F,Nat.add_comm];tauto
    rw [he] at hs
    have hd:p^(Nat.log p M-(h p-1))∣∑ n∈E,Nat.lcmUpto M/n:=Finset.dvd_sum (fun n hn=>hUw p hp n (hE hn))
    rw [←hs] at hpass
    exact (Nat.dvd_add_iff_left hd).mpr (hpass p hp)
  apply protected_sweep_completion P I F R h a M Pool hI ha hwide hP hFR' hFI' hsep' haF' hMF' hpass'
  intro p hp j hj hj' r hr hr'
  obtain ⟨hc,hs⟩:=hpool p hp j hj hj' r hr hr'
  refine ⟨hc,?_⟩
  intro n hn
  obtain ⟨hl,hu,hnR,hnF1,hnF2,hnq,hnc⟩:=hs n hn
  have hn0:0<n:=by omega
  have hnE1:n-1∉E:=by
    intro he
    have hh:=(hU0 (n-1) (hE he)).2.2.2.2
    rw [Nat.sub_add_cancel hn0] at hh
    exact hh hnR
  have hnE2:n+1∉E:=by
    intro he
    have hh:=(hU0 (n+1) (hE he)).2.2.2.1
    rw [Nat.add_sub_cancel] at hh
    exact hh hnR
  exact ⟨hl,hu,hnR,by simp [F,hnF1,hnE1],by simp [F,hnF2,hnE2],hnq,hnc⟩
#print axioms baseline_protected_completion
end Erdos287
