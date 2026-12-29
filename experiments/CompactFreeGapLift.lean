import CompactFreeLayerLift
import CompactProtectedGeometry
open scoped BigOperators
namespace Erdos287.FreeLayerLift

/-- All sites in a separated protected pool are freely adjustable.
Unlike the earlier parity-only lemma, any p-multiple pool with p>1 works. -/
theorem separated_replace_gap (S U T:Finset ℕ) (a M:ℕ)
    (hS:S⊆Finset.Icc a M) (hg:compactGapSafe S a M)
    (hT:T⊆U)
    (hU:∀ d∈U,a<d∧d<M∧d-1∈S∧d+1∈S)
    (hsep:∀ d∈U,d+1∉U):
    (S\U)∪T⊆Finset.Icc a M ∧ compactGapSafe ((S\U)∪T) a M := by
  have hUs:U⊆Finset.Icc a M:=fun d hd=>Finset.mem_Icc.mpr ⟨(hU d hd).1.le,(hU d hd).2.1.le⟩
  have hkeep:∀ d∈S,d∉U→d∈(S\U)∪T:=fun d hd hn=>Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd,hn⟩)
  refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hS) (hT.trans hUs),?_,?_,?_⟩
  · exact hkeep a hg.1 (fun hd=>lt_irrefl a (hU a hd).1)
  · exact hkeep M hg.2.1 (fun hd=>lt_irrefl M (hU M hd).2.1)
  · intro d hd hm
    by_cases h:d∈U
    · exact Or.inr (hkeep (d+1) (hU d h).2.2.2 (hsep d h))
    · by_cases h':d+1∈U
      · have he:d+1-1=d:=by omega
        exact Or.inl (hkeep d (he ▸ (hU (d+1) h').2.2.1) h)
      · exact (hg.2.2 d hd hm).imp (fun hd'=>hkeep d hd' h) (fun hd'=>hkeep (d+1) hd' h')

theorem multiple_pool_separated (p:ℕ) (U:Finset ℕ) (hp:1<p)
    (h:∀ d∈U,p∣d) : ∀ d∈U,d+1∉U := by
  intro d hd hnext
  have h1:p∣d:=h d hd
  have h2:p∣d+1:=h (d+1) hnext
  have hh:p∣1:=(Nat.dvd_add_iff_right h1).mpr h2
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hh)

/-- A fixed protected lower pool genuinely lifts a single-prime constraint
without ruining the gap rule. No claim about other primes unless their
weights are protected separately. -/
theorem gap_safe_free_layer_lift (S:Finset ℕ) (a M p e D:ℕ)
    (hp:p.Prime) (hD:0<D) (hv:D.factorization p=e+1)
    (R:ℕ→Finset ℕ)
    (hS:S⊆Finset.Icc a M) (hg:compactGapSafe S a M)
    (hcard:∀ i<e,p≤(R i).card+1)
    (hR:∀ i<e,∀ d∈R i,0<d∧d∣D∧d.factorization p=e-i)
    (hprotect:∀ i<e,∀ d∈R i,a<d∧d<M∧d-1∈S∧d+1∈S)
    (hN:(p:ℤ)∣∑ d∈S\((Finset.range e).biUnion R),((D/d:ℕ):ℤ)) :
    ∃ T⊆(Finset.range e).biUnion R,
      compactGapSafe ((S\((Finset.range e).biUnion R))∪T) a M ∧
      (p:ℤ)^(e+1)∣∑ d∈(S\((Finset.range e).biUnion R))∪T,((D/d:ℕ):ℤ) := by
  let U:=(Finset.range e).biUnion R
  have hMult:∀ d∈U,p∣d:=by
    intro d hd
    obtain ⟨i,hi,hr⟩:=Finset.mem_biUnion.mp hd
    have hi':i<e:=Finset.mem_range.mp hi
    obtain ⟨hd0,_,hval⟩:=hR i hi' d hr
    exact (hp.dvd_iff_one_le_factorization hd0.ne').mpr (by omega)
  have hprot:∀ d∈U,a<d∧d<M∧d-1∈S∧d+1∈S:=by
    intro d hd
    obtain ⟨i,hi,hr⟩:=Finset.mem_biUnion.mp hd
    exact hprotect i (Finset.mem_range.mp hi) d hr
  obtain ⟨T,hT,ht⟩:=actual_free_layers D p e hp hD hv R _ hN hcard hR
  refine ⟨T,hT,(separated_replace_gap S U T a M hS hg hT hprot (multiple_pool_separated p U hp.one_lt hMult)).2,?_⟩
  have hd:Disjoint (S\U) T:=Finset.disjoint_left.mpr (fun d hd ht=>(Finset.mem_sdiff.mp hd).2 (hT ht))
  rw [Finset.sum_union hd]
  exact ht

#print axioms separated_replace_gap
#print axioms gap_safe_free_layer_lift

/-- If free weights are divisible by an already cleared modulus Q,
replacing the free pool preserves that modulus exactly. -/
theorem replace_preserves_modulus (S U T:Finset ℕ) (w:ℕ→ℤ) (Q:ℤ)
    (hT:T⊆U) (hQ:Q∣∑ d∈S,w d)
    (hp:∀ d∈U,Q∣w d) : Q∣∑ d∈(S\U)∪T,w d := by
  have h1:Q∣∑ d∈S∩U,w d:=Finset.dvd_sum (fun d hd=>hp d (Finset.mem_inter.mp hd).2)
  have h2:Q∣∑ d∈T,w d:=Finset.dvd_sum (fun d hd=>hp d (hT hd))
  have hh:=Finset.sum_sdiff (f:=w) (Finset.inter_subset_left (s₁:=S) (s₂:=U))
  have he:S\(S∩U)=S\U:=by ext d;simp
  rw [he] at hh
  have hremain:Q∣∑ d∈S\U,w d:=by
    have h:=dvd_sub hQ h1
    rw [←hh] at h
    convert h using 1 <;> ring
  have hdis:Disjoint (S\U) T:=Finset.disjoint_left.mpr (fun d hd ht=>(Finset.mem_sdiff.mp hd).2 (hT ht))
  rw [Finset.sum_union hdis]
  exact dvd_add hremain h2
#print axioms replace_preserves_modulus
end Erdos287.FreeLayerLift
