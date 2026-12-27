import CarrierPairCertificate
open scoped BigOperators
namespace Erdos287

def forcedHalo (F:Finset ℕ):Finset ℕ:=F.image (fun n=>n-1) ∪ F.image (fun n=>n+1)
def parityFixed (S F:Finset ℕ) (a M:ℕ):Finset ℕ:= S∪{a,M}∪forcedHalo F
def parityExtend (S F:Finset ℕ) (a M k:ℕ):Finset ℕ:=
  parityFixed S F a M∪((Finset.Icc a M\F).filter (fun n=>n%2=k))

theorem parity_fixed_subset (S F:Finset ℕ) (a M:ℕ)
    (hS:S⊆Finset.Icc a M) (hab:a≤M)
    (hF:∀ n∈F,a<n∧n<M) :
    parityFixed S F a M⊆Finset.Icc a M:=by
  intro n hn
  unfold parityFixed forcedHalo at hn
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image] at hn
  rcases hn with ((hs|h|h)|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
  · exact hS hs
  · subst n; exact Finset.mem_Icc.mpr ⟨le_rfl,hab⟩
  · subst n; exact Finset.mem_Icc.mpr ⟨hab,le_rfl⟩
  · have h:=hF j hj; exact Finset.mem_Icc.mpr (by omega)
  · have h:=hF j hj; exact Finset.mem_Icc.mpr (by omega)

theorem parity_fixed_disjoint (S F:Finset ℕ) (a M:ℕ)
    (hSF:Disjoint S F)
    (hF:∀ n∈F,a<n∧n<M)
    (hsep:∀ n∈F,n+1∉F):
    Disjoint (parityFixed S F a M) F:=by
  apply Finset.disjoint_left.mpr
  intro n hn hf
  unfold parityFixed forcedHalo at hn
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image] at hn
  rcases hn with ((hs|he|he)|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
  · exact Finset.disjoint_left.mp hSF hs hf
  · have :=hF n hf;omega
  · have :=hF n hf;omega
  · have hp:=hF j hj
    exact hsep (j-1) hf (by rwa [show j-1+1=j by omega])
  · exact hsep j hj hf

theorem parity_extend_valid (S F:Finset ℕ) (a M k:ℕ)
    (hS:S⊆Finset.Icc a M) (hab:a≤M) (hSF:Disjoint S F)
    (hF:∀ n∈F,a<n∧n<M) (hsep:∀ n∈F,n+1∉F) (hk:k<2):
    gapSafe (parityExtend S F a M k) a M ∧
      S⊆parityExtend S F a M k ∧
      parityExtend S F a M k⊆Finset.Icc a M\F:=by
  have hT:=parity_fixed_subset S F a M hS hab hF
  have hD:=parity_fixed_disjoint S F a M hSF hF hsep
  have hS':S⊆parityFixed S F a M:=by
    intro n hn; simp [parityFixed,hn]
  have ht:parityFixed S F a M⊆parityExtend S F a M k:=Finset.subset_union_left
  refine ⟨⟨ht (by simp [parityFixed]),ht (by simp [parityFixed]),?_⟩,hS'.trans ht,?_⟩
  · intro n hn hm
    by_cases hf:n∈F
    · right; apply ht; apply Finset.mem_union_right
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n,hf,rfl⟩)
    by_cases hf':n+1∈F
    · left; apply ht; apply Finset.mem_union_right
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n+1,hf',by omega⟩)
    have hpar:n%2=k∨(n+1)%2=k:=by omega
    rcases hpar with h|h
    · left; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hn,hm.le⟩,hf⟩,h⟩)
    · right; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hf'⟩,h⟩)
  · exact Finset.union_subset (fun n hn=>Finset.mem_sdiff.mpr ⟨hT hn,fun hf=>Finset.disjoint_left.mp hD hn hf⟩)
      (Finset.filter_subset _ _)

theorem parity_extend_sum (S F:Finset ℕ) (a M:ℕ)
    (hS:S⊆Finset.Icc a M) (hab:a≤M) (hSF:Disjoint S F)
    (hF:∀ n∈F,a<n∧n<M) (hsep:∀ n∈F,n+1∉F):
    gridMass (parityExtend S F a M 0)+gridMass (parityExtend S F a M 1)=
      gridMass (Finset.Icc a M\F)+gridMass (parityFixed S F a M):=by
  have ht:=parity_fixed_subset S F a M hS hab hF
  have hd:=parity_fixed_disjoint S F a M hSF hF hsep
  have hsub:parityFixed S F a M⊆Finset.Icc a M\F:=fun n hn=>
    Finset.mem_sdiff.mpr ⟨ht hn,fun hf=>Finset.disjoint_left.mp hd hn hf⟩
  have hu:parityExtend S F a M 0∪parityExtend S F a M 1=Finset.Icc a M\F:=by
    ext n
    simp only [parityExtend,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ((h|⟨h,_⟩)|(h|⟨h,_⟩))
      · exact hsub h
      · exact h
      · exact hsub h
      · exact h
    · intro h
      have hn:n%2=0∨n%2=1:=by omega
      tauto
  have hi:parityExtend S F a M 0∩parityExtend S F a M 1=parityFixed S F a M:=by
    ext n
    simp only [parityExtend,Finset.mem_inter,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ⟨h|⟨h1,h2⟩,h'|⟨h3,h4⟩⟩
      · exact h
      · exact h
      · exact h'
      · omega
    · intro h; exact ⟨Or.inl h,Or.inl h⟩
  unfold gridMass
  have h:=Finset.sum_union_inter (s₁:=parityExtend S F a M 0) (s₂:=parityExtend S F a M 1) (f:=fun n:ℕ=>(1:ℚ)/n)
  rw [hu,hi] at h
  linarith

#print axioms parity_extend_valid
#print axioms parity_extend_sum
end Erdos287
