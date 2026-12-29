import CompactSparseCoverage
open scoped BigOperators
namespace Erdos287.FreeLayerLift.TopMenuFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def appendBand (F:TopMenuFamily) (P:Finset ℕ) (X:ℕ)
    (hP:∀ p∈P,p.Prime ∧ X≤p ∧ 10*p≤11*X)
    (hX:(1000*F.oldProduct)^6≤X) (hmin:13≤X)
    (hOld:∀ q∈F.primes,q<X):TopMenuFamily := by
  classical
  have hm:100*F.oldProduct≤X:=by
    have hM:=F.oldProduct_pos
    have h:(1000*F.oldProduct)^1≤(1000*F.oldProduct)^6:=Nat.pow_le_pow_right (by positivity) (by decide)
    simp at h
    omega
  refine ⟨F.primes∪P,fun q=>if q∈P then F.sparseMenu q else F.menu q,
    max F.cap (P.sup fun q=>(F.sparseMenu q).card),?_,?_,?_,?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with h|h
    · exact F.prime q h
    · exact (hP q h).1
  · intro q hq
    rcases Finset.mem_union.mp hq with h|h
    · exact F.min_prime q h
    · exact hmin.trans (hP q h).2.1
  · intro q hq
    by_cases h:q∈P
    · simp only [if_pos h]
      refine ⟨(Finset.le_sup (f:=fun q=>(F.sparseMenu q).card) h).trans (le_max_right _ _),?_⟩
      intro k hk
      obtain ⟨he,hl,hu,hc,hk0,hkp⟩:=F.sparseMenu_props q (hm.trans (hP q h).2.1) k hk
      refine ⟨he,hl,hu,?_⟩
      intro a ha hd
      rcases Finset.mem_union.mp ha with ha|ha
      · exact hc a ha hd
      · have hqhi:10*q≤11*X:=(hP q h).2.2
        have hak:X≤a:=(hP a ha).2.1
        have hkX:k<X:=by omega
        exact (not_le_of_gt (lt_of_lt_of_le hkX hak)) (Nat.le_of_dvd hk0 hd)
    · have hqold:q∈F.primes:=(Finset.mem_union.mp hq).resolve_right h
      simp only [if_neg h]
      refine ⟨(F.top_props q hqold).1.trans (le_max_left _ _),?_⟩
      intro k hk
      obtain ⟨he,hl,hu,hc⟩:=(F.top_props q hqold).2 k hk
      refine ⟨he,hl,hu,?_⟩
      intro a ha hd
      rcases Finset.mem_union.mp ha with ha|ha
      · exact hc a ha hd
      · have hqmin:=F.min_prime q hqold
        have hk0:0<k:=by omega
        have hqX:=hOld q hqold
        have haX: X≤a:=(hP a ha).2.1
        have hka:k<a:=by omega
        exact (not_le_of_gt hka) (Nat.le_of_dvd hk0 hd)
  · intro q hq r
    by_cases h:q∈P
    · simpa only [if_pos h] using F.sparse_full q (hP q h).1 (hX.trans (hP q h).2.1) r
    · have hqold:q∈F.primes:=(Finset.mem_union.mp hq).resolve_right h
      simpa only [if_neg h] using F.full q hqold r

theorem appendBand_primes (F:TopMenuFamily) (P:Finset ℕ) (X:ℕ)
    (hP:∀ p∈P,p.Prime ∧ X≤p ∧ 10*p≤11*X)
    (hX:(1000*F.oldProduct)^6≤X) (hmin:13≤X)
    (hOld:∀ q∈F.primes,q<X):
    (F.appendBand P X hP hX hmin hOld).primes=F.primes∪P:=rfl

theorem appendBand_card (F:TopMenuFamily) (P:Finset ℕ) (X:ℕ)
    (hP:∀ p∈P,p.Prime ∧ X≤p ∧ 10*p≤11*X)
    (hX:(1000*F.oldProduct)^6≤X) (hmin:13≤X)
    (hOld:∀ q∈F.primes,q<X):
    (F.appendBand P X hP hX hmin hOld).primes.card=F.primes.card+P.card:=by
  rw [appendBand_primes]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro p hp hpp
  exact (not_le_of_gt (hOld p hp)) (hP p hpp).2.1

#print axioms appendBand_primes
#print axioms appendBand_card
end Erdos287.FreeLayerLift.TopMenuFamily
