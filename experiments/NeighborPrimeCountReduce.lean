import NeighborHitMinus
open scoped BigOperators
namespace Erdos287

/-- Explicit finite counting transfer for the plus-neighbor
prime incidences in a selected cofactor pool. Each hit can be
charged once to a congruence witness (t,p). -/
def plusPrimeHits (J P:Finset ℕ) (K:ℕ):Finset ℕ:=
  J.filter (fun j=>∃ p∈P,p∣K*j+1)
def plusPrimePairs (P:Finset ℕ) (K T:ℕ):Finset (ℕ×ℕ):=
  ((Finset.Icc 1 T).product P).filter (fun z=>Nat.ModEq K (z.1*z.2) 1)

theorem plus_prime_hit_count (J P:Finset ℕ) (K M T:ℕ)
    (hK:0<K)
    (hJ:∀ j∈J,K*j+1≤M)
    (hP:∀ p∈P,p.Prime∧M/p≤T):
    (plusPrimeHits J P K).card≤(plusPrimePairs P K T).card:=by
  classical
  have he:∀ j∈plusPrimeHits J P K,∃ z∈plusPrimePairs P K T,K*j+1=z.1*z.2:=by
    intro j hj
    obtain ⟨hjJ,p,hp,hpd⟩:=Finset.mem_filter.mp hj
    obtain ⟨t,ht0,htM,ht,hm,_⟩:=neighbor_prime_cofactor K j M p hK (hP p hp).1 (hJ j hjJ) hpd
    exact ⟨(t,p),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ht0,htM.trans (hP p hp).2⟩,hp⟩,hm⟩,ht⟩
  let f:ℕ→ℕ×ℕ:=fun j=>if h:j∈plusPrimeHits J P K then Classical.choose (he j h) else (0,0)
  have hf:∀ j∈plusPrimeHits J P K,f j∈plusPrimePairs P K T∧K*j+1=(f j).1*(f j).2:=by
    intro j hj
    simp only [f,dite_eq_left hj]
    exact Classical.choose_spec (he j hj)
  have hinj:Set.InjOn f ↑(plusPrimeHits J P K):=by
    intro j hj k hk h
    have h1:K*j+1=(f j).1*(f j).2:=(hf j hj).2
    have h2:K*k+1=(f k).1*(f k).2:=(hf k hk).2
    rw [h] at h1
    exact neighbor_plus_injective K (f k).1 (f k).2 j k hK h1 h2
  have hsub:(plusPrimeHits J P K).image f⊆plusPrimePairs P K T:=by
    intro z hz
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hz
    exact (hf j hj).1
  have hc:=Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj] at hc

#print axioms plus_prime_hit_count
end Erdos287
