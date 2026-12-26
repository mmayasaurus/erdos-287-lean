import ProtectedSweepStep
import ProtectedReserveInterpolation
open scoped BigOperators
namespace Erdos287

/-- Full-precision completion of any separated baseline mask
with a passing high digit condition and preallocated reserve.
Only one low correction per valuation layer is needed. -/
theorem protected_sweep_completion (P I F R:Finset ℕ) (h:ℕ→ℕ) (a M:ℕ)
    (Pool:ℕ→ℕ→ℕ→Finset ℕ)
    (hI:I=Finset.Icc a M) (ha:0<a) (hwide:2*a<M)
    (hP:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M)
    (hFR:Disjoint F R) (hFI:F⊆I) (hsep:separatedHoles F) (haF:a∉F) (hMF:M∉F)
    (hpass:∀ p∈P,p^(Nat.log p M-(h p-1))∣∑ n∈I\F,Nat.lcmUpto M/n)
    (hpool:∀ p∈P,∀ (j:ℕ), (0 < j) → (j < h p) →∀ (r:ℕ), (0 < r) → (r < p) →
        2*(∑ p∈P,(h p-1))<(Pool p j r).card ∧
        ∀ n∈Pool p j r,a<n ∧ n<M ∧ n∈R ∧ n-1∉F ∧ n+1∉F ∧
          (∀ q∈P,q≠p→¬q∣n) ∧ ∃ c:ℕ,n=p^j*c ∧ c%p=r) :
    ∃ S⊆I\F,gapSafe S a M ∧
      (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
      ((I\F)\S).card≤∑ p∈P,(h p-1) := by
  classical
  have hs:=protected_sweep_initial P I F R h a M (fun p hp=>by have hh:=hP p hp;omega) hsep haF hMF hpass
  obtain ⟨k,hk,hzero⟩:=maximal_layer_induction P (fun p=>h p-1) (protectedSweepState P I F R h a M) hs
    (fun k state p hp hkp hmax=>protected_sweep_step P I F R h k a M Pool hI ha hwide hP hFR hpool state p hp hkp hmax)
  obtain ⟨_,_,G,f,hGI,hGR,hFG,hsepFG,haFG,hMFG,hGf,hinj,hpassFG⟩:=hk
  let S:=I\(F∪G)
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
    rw [hzero p hp,Nat.card_Ioo]
    omega
  have hS:S⊆I\F:=by intro n hn;exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hn).1,fun hf=>(Finset.mem_sdiff.mp hn).2 (Finset.mem_union_left _ hf)⟩
  refine ⟨S,hS,?_,?_,?_⟩
  · refine ⟨Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,haFG⟩,
      Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,hMFG⟩,?_⟩
    intro n hn hm
    by_cases hh:n∈F∪G
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hsepFG n hh⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨by rw [hI];exact Finset.mem_Icc.mpr ⟨hn,hm.le⟩,hh⟩)
  · intro p hp
    simpa [S,hzero p hp] using hpassFG p hp
  · have he:(I\F)\S⊆G:=by
      intro n hn
      obtain ⟨hnI,hnS⟩:=Finset.mem_sdiff.mp hn
      obtain ⟨hnI,hnF⟩:=Finset.mem_sdiff.mp hnI
      by_contra hnG
      exact hnS (Finset.mem_sdiff.mpr ⟨hnI,by simp [hnF,hnG]⟩)
    exact (Finset.card_le_card he).trans hc'
#print axioms protected_sweep_completion
end Erdos287
