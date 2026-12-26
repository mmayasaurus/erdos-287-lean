import ActualHighPathTransfer
open scoped BigOperators
namespace Erdos287

/-- Neutrality of a full signed difference follows from equal sums. -/
theorem full_signed_delta_zero {G:Type*} [AddCommGroup G]
    (A B:Finset ℕ) (w:ℕ→G) (h:(∑ n∈B,w n)=(∑ n∈A,w n)) :
    signedDelta A B w ((A\B)∪(B\A))=0 := by
  classical
  unfold signedDelta
  rw [Finset.inter_eq_left.mpr (Finset.subset_union_right),Finset.inter_eq_left.mpr (Finset.subset_union_left)]
  have h1 := Finset.sum_sdiff (f:=w) (Finset.inter_subset_left : A∩B⊆A)
  have h2 := Finset.sum_sdiff (f:=w) (Finset.inter_subset_right : A∩B⊆B)
  have ha:A\(A∩B)=A\B := by ext n; simp
  have hb:B\(A∩B)=B\A := by ext n; simp
  rw [ha] at h1
  rw [hb] at h2
  exact sub_eq_zero.mpr (add_right_cancel (h2.trans (h.trans h1.symm)))

/-- Restrict the signed difference to its nonzero support. -/
theorem supported_signed_delta_zero {G:Type*} [AddCommGroup G] [DecidableEq G]
    (A B:Finset ℕ) (w:ℕ→G) (h:(∑ n∈B,w n)=(∑ n∈A,w n)) :
    signedDelta A B w (((A\B)∪(B\A)).filter (fun n=>w n≠0))=0 := by
  classical
  have he := full_signed_delta_zero A B w h
  unfold signedDelta at *
  rw [Finset.inter_eq_left.mpr (Finset.subset_union_right),Finset.inter_eq_left.mpr (Finset.subset_union_left)] at he
  have h1:(B\A)∩((A\B)∪(B\A)).filter (fun n=>w n≠0)=(B\A).filter (fun n=>w n≠0) := by
    ext n
    simp only [Finset.mem_inter,Finset.mem_filter,Finset.mem_union]
    tauto
  have h2:(A\B)∩((A\B)∪(B\A)).filter (fun n=>w n≠0)=(A\B).filter (fun n=>w n≠0) := by
    ext n
    simp only [Finset.mem_inter,Finset.mem_filter,Finset.mem_union]
    tauto
  rw [h1,h2]
  have hf (S:Finset ℕ) : ∑ n∈S.filter (fun n=>w n≠0),w n=∑ n∈S,w n := by
    have hs := Finset.sum_filter_add_sum_filter_not S (fun n=>w n≠0) w
    have hz:∑ n∈S.filter (fun n=>¬w n≠0),w n=0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simpa using (Finset.mem_filter.mp hn).2
    rwa [hz,add_zero] at hs
  rwa [hf,hf]

theorem actual_high_cell_neutral (A B:Finset ℕ) (M:ℕ) (R:Finset ℕ) (k:ℕ→ℕ)
    (p:ℕ) (hp:p∈R)
    (h:(∑ n∈B,Nat.lcmUpto M/n)≡(∑ n∈A,Nat.lcmUpto M/n) [MOD p^(k p)]) :
    signedDelta A B (fun n=>highSupportWeight M R k n (some p))
      (highSupportSites A B M R k (some p))=0 := by
  classical
  have hs : (∑ n∈B,highSupportWeight M R k n (some p))=
      ∑ n∈A,highSupportWeight M R k n (some p) := by
    unfold highSupportWeight
    rw [←Nat.cast_sum,←Nat.cast_sum]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    simpa [highSupportMod,hp] using h
  have he : highSupportSites A B M R k (some p)=
      ((A\B)∪(B\A)).filter (fun n=>highSupportWeight M R k n (some p)≠0) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hn
      apply Finset.mem_filter.mpr
      refine ⟨hm,?_⟩
      intro hz
      have hh := (ZMod.natCast_eq_zero_iff _ _).mp hz
      exact hd (by simpa [highSupportMod,hp] using hh)
    · intro hn
      obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hn
      apply Finset.mem_filter.mpr
      refine ⟨hm,?_⟩
      intro hd
      apply hz
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (by simpa [highSupportMod,hp] using hd)
  rw [he]
  exact supported_signed_delta_zero A B _ hs

/-- One-block certificates for whole short or proper-power rows,
and singleton certificates for inactive sites. -/
structure LocalRowCertificate {G:Type*} [AddCommGroup G]
    (A B C E:Finset ℕ) (w:ℕ→G) (M Q:ℕ) where
  blocks : Finset (Finset ℕ)
  cover : blocks.biUnion id=C
  disjoint : (↑blocks:Set (Finset ℕ)).PairwiseDisjoint id
  neutral : ∀ H∈blocks,signedDelta A B w H=0
  mixed : ∀ H∈blocks,(∃ n∈A\B,n∈H)→(∃ n∈B\A,n∈H)→H⊆E
  budget : ∀ H∈blocks,H⊆E ∨ ∃ s:ℕ,H.card≤s+1 ∧ Q*s≤M

def whole_row_certificate {G:Type*} [AddCommGroup G]
    (A B C E:Finset ℕ) (w:ℕ→G) (M Q:ℕ)
    (hz:signedDelta A B w C=0) (hC:C⊆E) :
    LocalRowCertificate A B C E w M Q where
  blocks:={C}
  cover:=by simp
  disjoint:=by simp
  neutral:=by intro H hH; have he:H=C:=Finset.mem_singleton.mp hH; subst H; exact hz
  mixed:=by intro H hH _ _; have he:H=C:=Finset.mem_singleton.mp hH; subst H; exact hC
  budget:=by intro H hH; have he:H=C:=Finset.mem_singleton.mp hH; subst H; exact Or.inl hC

noncomputable def inactive_row_certificate {G:Type*} [AddCommGroup G]
    (A B C E:Finset ℕ) (w:ℕ→G) (M Q:ℕ)
    (hz:∀ n∈C,w n=0) : LocalRowCertificate A B C E w M Q := by
  classical
  refine ⟨C.image (fun n=>{n}),?_,?_,?_,?_,?_⟩
  · ext n
    constructor
    · intro hn
      obtain ⟨H,hH,hn⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hH
      exact (Finset.mem_singleton.mp hn).symm ▸ hj
    · intro hn
      exact Finset.mem_biUnion.mpr ⟨{n},Finset.mem_image.mpr ⟨n,hn,rfl⟩,by simp⟩
  · intro H hH J hJ hne
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hJ
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact hne (congrArg (fun j:ℕ=>({j}:Finset ℕ)) ((Finset.mem_singleton.mp hx).symm.trans (Finset.mem_singleton.mp hx')))
  · intro H hH
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hH
    unfold signedDelta
    have h1 : ∑ j∈(B\A)∩({n}:Finset ℕ),w j=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have he := Finset.mem_singleton.mp (Finset.mem_inter.mp hj).2
      subst j
      exact hz n hn
    have h2 : ∑ j∈(A\B)∩({n}:Finset ℕ),w j=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have he := Finset.mem_singleton.mp (Finset.mem_inter.mp hj).2
      subst j
      exact hz n hn
    rw [h1,h2,sub_zero]
  · intro H hH ⟨n,hn,hnh⟩ ⟨m,hm,hmh⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hH
    have he := Finset.mem_singleton.mp hnh
    have he' := Finset.mem_singleton.mp hmh
    subst n; subst m
    exact ((Finset.mem_sdiff.mp hn).2 (Finset.mem_sdiff.mp hm).1).elim
  · intro H hH
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hH
    exact Or.inr ⟨0,by simp,by simp⟩
#print axioms full_signed_delta_zero
#print axioms supported_signed_delta_zero
#print axioms actual_high_cell_neutral
#print axioms whole_row_certificate
#print axioms inactive_row_certificate
end Erdos287
