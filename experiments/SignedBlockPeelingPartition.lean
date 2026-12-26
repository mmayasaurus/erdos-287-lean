import MixedZeroSupportBound
open scoped BigOperators
namespace Erdos287

/-- After separately peeling pure neutral blocks, the residual
    signed union is again zero-sum. Its primitive partition is
    purely mixed and covers exactly the residual. -/
theorem mixed_residual_partition {G:Type*} [AddCommGroup G]
    (P N:Finset ℕ) (w:ℕ→G)
    (hdis:Disjoint P N) (hz:(∑ n∈P,w n)=(∑ n∈N,w n))
    (hpf:∀ H⊆P,H.Nonempty→(∑ n∈H,w n)≠0)
    (hnf:∀ H⊆N,H.Nonempty→(∑ n∈H,w n)≠0) :
    ∃ Q:Finset (Finset ℕ),Q.biUnion id=P∪N ∧
      (↑Q:Set (Finset ℕ)).PairwiseDisjoint id ∧
      ∀ H∈Q,primitiveZero (fun n=>if n∈P then w n else -w n) H ∧
        (H∩P).Nonempty ∧ (H∩N).Nonempty := by
  classical
  let v := fun n=>if n∈P then w n else -w n
  have hp : ∑ n∈P,v n=∑ n∈P,w n := Finset.sum_congr rfl (fun n hn=>by simp [v,hn])
  have hn : ∑ n∈N,v n=-(∑ n∈N,w n) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hnp : n∉P := fun h=>Finset.disjoint_left.mp hdis h hn
    simp [v,hnp]
  have hzero : ∑ n∈P∪N,v n=0 := by rw [Finset.sum_union hdis,hp,hn,hz,add_neg_cancel]
  obtain ⟨Q,hQ,hQd,hprim⟩ := zero_partition v (P∪N) hzero
  refine ⟨Q,hQ,hQd,?_⟩
  intro H hH
  have hsub : H⊆P∪N := by
    intro n hn
    rw [←hQ]
    exact Finset.mem_biUnion.mpr ⟨H,hH,hn⟩
  have hp := hprim H hH
  exact ⟨hp,residual_primitive_mixed P N H w hdis hsub hp.1 hp.2.1 hpf hnf⟩

/-- Overall mixed support after optimal pure peeling is at most
    the two zero-sum-free bounds. Each primitive residual block
    uses both signs, and their union is exactly the remaining core. -/
theorem signed_partition_small_mixed_core {G:Type*} [AddCommGroup G]
    (P N:Finset ℕ) (w:ℕ→G) (B:ℕ)
    (hdis:Disjoint P N) (hz:(∑ n∈P,w n)=(∑ n∈N,w n))
    (hbP:∀ T⊆P,(∀ H⊆T,H.Nonempty→(∑ n∈H,w n)≠0)→T.card≤B)
    (hbN:∀ T⊆N,(∀ H⊆T,H.Nonempty→(∑ n∈H,w n)≠0)→T.card≤B) :
    ∃ P'⊆P,∃ N'⊆N,∃ Q:Finset (Finset ℕ),
      (∑ n∈P\P',w n)=0 ∧ (∑ n∈N\N',w n)=0 ∧
      Q.biUnion id=P'∪N' ∧ (Q.biUnion id).card≤2*B ∧
      (↑Q:Set (Finset ℕ)).PairwiseDisjoint id ∧
      ∀ H∈Q,primitiveZero (fun n=>if n∈P then w n else -w n) H ∧
        (H∩P').Nonempty ∧ (H∩N').Nonempty := by
  classical
  obtain ⟨P',hp,N',hn,hp0,hn0,hres,hcard,hpf,hnf⟩ :=
    signed_residual_count_bound P N w B hz hbP hbN
  have hd : Disjoint P' N' := hdis.mono hp hn
  obtain ⟨Q,hQ,hQd,hprim⟩ := mixed_residual_partition P' N' w hd hres hpf hnf
  refine ⟨P',hp,N',hn,Q,hp0,hn0,hQ,?_,hQd,?_⟩
  · rw [hQ,Finset.card_union_of_disjoint hd]
    exact hcard
  · intro H hH
    obtain ⟨hprim',h1,h2⟩ := hprim H hH
    have hsub : H⊆P'∪N' := by
      intro n hn'
      rw [←hQ]
      exact Finset.mem_biUnion.mpr ⟨H,hH,hn'⟩
    have he : ∀ n∈H,(if n∈P then w n else -w n)=(if n∈P' then w n else -w n) := by
      intro n hn'
      rcases Finset.mem_union.mp (hsub hn') with hh|hh
      · simp [hh,hp hh]
      · have hnp : n∉P := fun hh'=>Finset.disjoint_left.mp hdis hh' (hn hh)
        have hnp' : n∉P' := fun hh'=>hnp (hp hh')
        simp [hnp,hnp']
    refine ⟨⟨hprim'.1,?_,?_⟩,h1,h2⟩
    · rw [Finset.sum_congr rfl he]
      exact hprim'.2.1
    · intro T hT hne
      rw [Finset.sum_congr rfl (fun n hn=>he n (hT.subset hn))]
      exact hprim'.2.2 T hT hne

#print axioms mixed_residual_partition
#print axioms signed_partition_small_mixed_core
end Erdos287
