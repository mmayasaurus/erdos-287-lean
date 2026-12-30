import CompactDyadicTrimTag
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem dyadic_tag_avoid (B j:ℕ) (I:Finset ℕ) (R:ℕ→ℕ) (Q K:Finset ℕ)
    (hj:0<j) (h5:5∣B) (hP:∀ q∈I,q.Prime∧R q≤Nat.log q B)
    (hjn:j≤Nat.log 2 B-R 2) (hlarge:∀ q∈I,1<q^(Nat.log q B-R q+1))
    (hx:100≤B/2^j)
    (hQ:∀ t∈Q,t.Prime∧2<t∧(∀ q∈I,q<t)∧9*(B/2^j/2)<10*t∧t≤B/2^j/2)
    (hK:∀ d∈I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q)),2^j∣d→d∈K)
    (hcard:K.card<Q.card):
    ∃ F:Finset ℕ,F.card≤1 ∧
      (∀ k∈F,(B+4)/5<2^j*k∧2^j*k<B∧Even (2^j*k)∧
        (∀ q∈I,2≤q→¬q∣k)∧
        2^j*k∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
        2^j*k∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))) ∧
      (∀ x:ZMod 2,∃ T⊆F,(∑ k∈T,(k:ZMod 2)⁻¹)=x) := by
  have h2:0<2^j:=by positivity
  have hex:∃ t∈Q,2^j*t∉K:=by
    by_contra! h
    have hsub:Q.image (fun t=>2^j*t)⊆K:=Finset.image_subset_iff.mpr h
    have hc:=Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun x hx y hy h=>Nat.eq_of_mul_eq_mul_left h2 h)] at hc
    omega
  obtain ⟨t,ht,hn⟩:=hex
  obtain ⟨hp,hpt,hpI,hl,hh⟩:=hQ t ht
  have hg:=dyadic_trim_tag B j t I R hj h5 hp hpt hpI hP hjn hlarge hx hl hh
  refine ⟨{t},by simp,?_,dyadic_single_menu t hp hpt⟩
  intro k hk
  have he:k=t:=Finset.mem_singleton.mp hk
  subst k
  exact ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2,fun h=>hn (hK _ h (dvd_mul_right _ _))⟩

theorem dyadic_trimmed_supply : ∀ H L:ℕ,∃ C:ℕ,∀ B j:ℕ,∀ I:Finset ℕ,∀ R:ℕ→ℕ,
    3≤H→0<j→1000≤B→5∣B→
    (∀ q∈I,q.Prime∧q≤H∧R q≤Nat.log q B)→
    j≤Nat.log 2 B-R 2→(∀ q∈I,1<q^(Nat.log q B-R q+1))→
    2*I.card<L→(∀ q∈I,q^R q≤2^j)→
    2*(C+2*max H 8+1000)+3≤(B/2^j)/2→
    ∃ F:Finset ℕ,F.card≤1 ∧
      (∀ k∈F,(B+4)/5<2^j*k∧2^j*k<B∧Even (2^j*k)∧
        (∀ q∈I,2≤q→¬q∣k)∧
        2^j*k∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
        2^j*k∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))) ∧
      (∀ x:ZMod 2,∃ T⊆F,(∑ k∈T,(k:ZMod 2)⁻¹)=x) := by
  intro H L
  obtain ⟨C,hC⟩:=eventually_many_large_primes L
  refine ⟨C,?_⟩
  intro B j I R hH hj hB h5 hP hjn hh hL hK hscale
  obtain ⟨Q,hcard,hQ⟩:=hC H (B/2^j/2) (by omega)
  let K:=((I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))).filter (fun d=>2^j∣d))
  have hc:K.card≤2*I.card:=all_trim_neighbor_high_card ((B+4)/5) B 2 j I R (by decide) hj (by omega)
    (fun q hq=>⟨(hP q hq).1,(hP q hq).2.2⟩) hK
  have hX:100≤B/2^j:=by have hh:=Nat.div_le_self (B/2^j) 2;omega
  apply dyadic_tag_avoid B j I R Q K hj h5 (fun q hq=>⟨(hP q hq).1,(hP q hq).2.2⟩) hjn hh hX
  · intro t ht
    obtain ⟨hp,hpt,_,hl,hu⟩:=hQ t ht
    refine ⟨hp,by omega,fun q hq=>by have :=(hP q hq).2.1;omega,hl,hu⟩
  · intro d hd h
    exact Finset.mem_filter.mpr ⟨hd,h⟩
  · omega

theorem dyadic_trimmed_supply_low : ∀ H L:ℕ,∃ C:ℕ,∀ B j:ℕ,∀ I:Finset ℕ,∀ R:ℕ→ℕ,
    3≤H→0<j→1000≤B→5∣B→
    (∀ q∈I,q.Prime∧q≤H∧R q≤Nat.log q B)→
    j≤Nat.log 2 B-R 2→(∀ q∈I,1<q^(Nat.log q B-R q+1))→
    2*(∑ q∈I,q^R q)<L→
    2*(C+2*max H 8+1000)+3≤(B/2^j)/2→
    ∃ F:Finset ℕ,F.card≤1 ∧
      (∀ k∈F,(B+4)/5<2^j*k∧2^j*k<B∧Even (2^j*k)∧
        (∀ q∈I,2≤q→¬q∣k)∧
        2^j*k∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
        2^j*k∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))) ∧
      (∀ x:ZMod 2,∃ T⊆F,(∑ k∈T,(k:ZMod 2)⁻¹)=x) := by
  intro H L
  obtain ⟨C,hC⟩:=eventually_many_large_primes L
  refine ⟨C,?_⟩
  intro B j I R hH hj hB h5 hP hjn hh hL hscale
  obtain ⟨Q,hcard,hQ⟩:=hC H (B/2^j/2) (by omega)
  let K:=I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))
  have hc:K.card≤2*(∑ q∈I,q^R q):=all_trim_neighbor_card ((B+4)/5) B I R (by omega)
    (fun q hq=>⟨(hP q hq).1,(hP q hq).2.2⟩)
  have hX:100≤B/2^j:=by have hh:=Nat.div_le_self (B/2^j) 2;omega
  apply dyadic_tag_avoid B j I R Q K hj h5 (fun q hq=>⟨(hP q hq).1,(hP q hq).2.2⟩) hjn hh hX
  · intro t ht
    obtain ⟨hp,hpt,_,hl,hu⟩:=hQ t ht
    refine ⟨hp,by omega,fun q hq=>by have :=(hP q hq).2.1;omega,hl,hu⟩
  · intro d hd h
    exact hd
  · omega

#print axioms dyadic_tag_avoid
#print axioms dyadic_trimmed_supply
#print axioms dyadic_trimmed_supply_low
end Erdos287.FreeLayerLift
