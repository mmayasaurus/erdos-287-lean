import PureZeroPeeling
import HighMaskZeroFreeBound
open scoped BigOperators
namespace Erdos287

/-- Signed residual support has an elementary finite bound: each
    half is separately zero-sum-free. The residue group size is one
    admissible bound; sharper estimates can be substituted. -/
theorem signed_residual_count_bound {G:Type*} [AddCommGroup G]
    (P N:Finset ℕ) (w:ℕ→G) (B:ℕ)
    (hz:(∑ n∈P,w n)=(∑ n∈N,w n))
    (hbP:∀ T⊆P,(∀ H⊆T,H.Nonempty→(∑ n∈H,w n)≠0)→T.card≤B)
    (hbN:∀ T⊆N,(∀ H⊆T,H.Nonempty→(∑ n∈H,w n)≠0)→T.card≤B) :
    ∃ P'⊆P,∃ N'⊆N,
      (∑ n∈P\P',w n)=0 ∧ (∑ n∈N\N',w n)=0 ∧
      (∑ n∈P',w n)=(∑ n∈N',w n) ∧ P'.card+N'.card≤2*B ∧
      (∀ H⊆P',H.Nonempty→(∑ n∈H,w n)≠0) ∧
      (∀ H⊆N',H.Nonempty→(∑ n∈H,w n)≠0) := by
  obtain ⟨P',hp,N',hn,hp0,hn0,hres,hpf,hnf⟩ := signed_pure_zero_peeling P N w hz
  have hpB:=hbP P' hp hpf
  have hnB:=hbN N' hn hnf
  exact ⟨P',hp,N',hn,hp0,hn0,hres,by omega,hpf,hnf⟩

theorem signed_residual_fintype_bound {G:Type*} [AddCommGroup G] [Fintype G]
    (P N:Finset ℕ) (w:ℕ→G)
    (hP:0∉P) (hN:0∉N)
    (hz:(∑ n∈P,w n)=(∑ n∈N,w n)) :
    ∃ P'⊆P,∃ N'⊆N,
      (∑ n∈P\P',w n)=0 ∧ (∑ n∈N\N',w n)=0 ∧
      (∑ n∈P',w n)=(∑ n∈N',w n) ∧ P'.card+N'.card+2≤2*Fintype.card G ∧
      (∀ H⊆P',H.Nonempty→(∑ n∈H,w n)≠0) ∧
      (∀ H⊆N',H.Nonempty→(∑ n∈H,w n)≠0) := by
  obtain ⟨P',hp,N',hn,hp0,hn0,hres,hpf,hnf⟩ := signed_pure_zero_peeling P N w hz
  have hpB:=zero_free_card_bound P' w (fun h=>hP (hp h)) hpf
  have hnB:=zero_free_card_bound N' w (fun h=>hN (hn h)) hnf
  exact ⟨P',hp,N',hn,hp0,hn0,hres,by omega,hpf,hnf⟩

/-- A primitive signed block within the residual must contain both
    signs, because neither residual side contains a nonempty zero sum. -/
theorem residual_primitive_mixed {G:Type*} [AddCommGroup G]
    (P N H:Finset ℕ) (w:ℕ→G) (hdis:Disjoint P N)
    (hH:H⊆P∪N) (hne:H.Nonempty)
    (hzero:∑ n∈H,(if n∈P then w n else -w n)=0)
    (hpf:∀ T⊆P,T.Nonempty→(∑ n∈T,w n)≠0)
    (hnf:∀ T⊆N,T.Nonempty→(∑ n∈T,w n)≠0) :
    (H∩P).Nonempty ∧ (H∩N).Nonempty := by
  classical
  constructor
  · by_contra! hh
    have hsub : H⊆N := by
      intro n hn
      rcases Finset.mem_union.mp (hH hn) with hp|hn'
      · have h:=Finset.mem_inter.mpr ⟨hn,hp⟩
        rw [hh] at h
        exact (Finset.notMem_empty n h).elim
      · exact hn'
    have he : (∑ n∈H,(if n∈P then w n else -w n))=-(∑ n∈H,w n) := by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      have hnp : n∉P := fun h=> (Finset.disjoint_left.mp hdis) h (hsub hn)
      simp [hnp]
    rw [he,neg_eq_zero] at hzero
    exact hnf H hsub hne hzero
  · by_contra! hh
    have hsub : H⊆P := by
      intro n hn
      rcases Finset.mem_union.mp (hH hn) with hp|hn'
      · exact hp
      · have h:=Finset.mem_inter.mpr ⟨hn,hn'⟩
        rw [hh] at h
        exact (Finset.notMem_empty n h).elim
    have he : (∑ n∈H,(if n∈P then w n else -w n))=(∑ n∈H,w n) :=
      Finset.sum_congr rfl (fun n hn=>by simp [hsub hn])
    rw [he] at hzero
    exact hpf H hsub hne hzero

#print axioms signed_residual_count_bound
#print axioms signed_residual_fintype_bound
#print axioms residual_primitive_mixed
end Erdos287
