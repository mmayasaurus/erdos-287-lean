import CompactUniformTagPolynomial
import CompactUnifiedTrimSupply
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem actual_trimmed_supply_poly : ∃ C:ℕ,∀ H L B p j:ℕ,∀ I:Finset ℕ,∀ R:ℕ→ℕ,
    p.Prime→3≤p→p≤H→0<j→1000≤B→5∣B→
    (∀ q∈I,q.Prime∧q≤H∧R q≤Nat.log q B)→
    j≤Nat.log p B-R p→(∀ q∈I,max p 8<q^(Nat.log q B-R q+1))→
    2*I.card<L→(∀ q∈I,q^R q≤p^j)→
    2*(C+160000*(L+1)^2+2*max H 8+1000)+3≤(B/p^j)/p→
    ∃ F:Finset ℕ,F.card≤(deepBase p).card ∧
      (∀ k∈F,(B+4)/5<p^j*k∧p^j*k<B∧Even (p^j*k)∧
        (∀ q∈I,p≤q→¬q∣k)∧
        p^j*k∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
        p^j*k∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) := by
  obtain ⟨C,hC⟩:=polynomial_large_prime_tags
  refine ⟨C,?_⟩
  intro H L B p j I R hp h3 hpH hj hB h5 hP hjn hh hL hK hscale
  have hb:=actual_tag_hi_bound p (B/p^j) hp h3
  obtain ⟨Q,hcard,hQ⟩:=hC H L (actualTagHi p (B/p^j)) (by omega)
  have hq:∀ t∈Q,t.Prime∧max p 8<t∧(∀ q∈I,q<t)∧
      9*actualTagHi p (B/p^j)<10*t∧t≤actualTagHi p (B/p^j):=by
    intro t ht
    obtain ⟨h1,h2,h3',h9,h4⟩:=hQ t ht
    refine ⟨h1,by omega,fun q hq=>by have :=(hP q hq).2.1;omega,by omega,h4⟩
  have hX:1000≤B/p^j:=by
    have h1:=Nat.div_mul_le_self (B/p^j) p
    have h2:=Nat.mul_le_mul_right ((B/p^j)/p) h3
    have h3':(B/p^j)/p≤B/p^j:=Nat.div_le_self _ _
    omega
  exact actual_protected_tag_menu B p j I R Q hp h3 hj hB h5
    (fun q hq=>⟨(hP q hq).1,(hP q hq).2.2⟩) hq hX (by omega) hjn hh hK (by omega)

theorem actual_trimmed_supply_low_poly : ∃ C:ℕ,∀ H L B p j:ℕ,∀ I:Finset ℕ,∀ R:ℕ→ℕ,
    p.Prime→3≤p→p≤H→0<j→1000≤B→5∣B→
    (∀ q∈I,q.Prime∧q≤H∧R q≤Nat.log q B)→
    j≤Nat.log p B-R p→(∀ q∈I,max p 8<q^(Nat.log q B-R q+1))→
    2*(∑ q∈I,q^R q)<L→
    2*(C+160000*(L+1)^2+2*max H 8+1000)+3≤(B/p^j)/p→
    ∃ F:Finset ℕ,F.card≤(deepBase p).card ∧
      (∀ k∈F,(B+4)/5<p^j*k∧p^j*k<B∧Even (p^j*k)∧
        (∀ q∈I,p≤q→¬q∣k)∧
        p^j*k∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
        p^j*k∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) := by
  obtain ⟨C,hC⟩:=polynomial_large_prime_tags
  refine ⟨C,?_⟩
  intro H L B p j I R hp h3 hpH hj hB h5 hP hjn hh hL hscale
  have hb:=actual_tag_hi_bound p (B/p^j) hp h3
  obtain ⟨Q,hcard,hQ⟩:=hC H L (actualTagHi p (B/p^j)) (by omega)
  have hq:∀ t∈Q,t.Prime∧max p 8<t∧(∀ q∈I,q<t)∧
      9*actualTagHi p (B/p^j)<10*t∧t≤actualTagHi p (B/p^j):=by
    intro t ht
    obtain ⟨h1,h2,h3',h9,h4⟩:=hQ t ht
    refine ⟨h1,by omega,fun q hq=>by have :=(hP q hq).2.1;omega,by omega,h4⟩
  have hX:1000≤B/p^j:=by
    have h1:=Nat.div_mul_le_self (B/p^j) p
    have h2:=Nat.mul_le_mul_right ((B/p^j)/p) h3
    have h3':(B/p^j)/p≤B/p^j:=Nat.div_le_self _ _
    omega
  exact actual_protected_tag_menu_low B p j I R Q hp h3 hj hB h5
    (fun q hq=>⟨(hP q hq).1,(hP q hq).2.2⟩) hq hX (by omega) hjn hh (by omega)
theorem dyadic_trimmed_supply_poly : ∃ C:ℕ,∀ H L B j:ℕ,∀ I:Finset ℕ,∀ R:ℕ→ℕ,
    3≤H→0<j→1000≤B→5∣B→
    (∀ q∈I,q.Prime∧q≤H∧R q≤Nat.log q B)→
    j≤Nat.log 2 B-R 2→(∀ q∈I,1<q^(Nat.log q B-R q+1))→
    2*I.card<L→(∀ q∈I,q^R q≤2^j)→
    2*(C+160000*(L+1)^2+2*max H 8+1000)+3≤(B/2^j)/2→
    ∃ F:Finset ℕ,F.card≤1 ∧
      (∀ k∈F,(B+4)/5<2^j*k∧2^j*k<B∧Even (2^j*k)∧
        (∀ q∈I,2≤q→¬q∣k)∧
        2^j*k∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
        2^j*k∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))) ∧
      (∀ x:ZMod 2,∃ T⊆F,(∑ k∈T,(k:ZMod 2)⁻¹)=x) := by
  obtain ⟨C,hC⟩:=polynomial_large_prime_tags
  refine ⟨C,?_⟩
  intro H L B j I R hH hj hB h5 hP hjn hh hL hK hscale
  obtain ⟨Q,hcard,hQ⟩:=hC H L (B/2^j/2) (by omega)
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

theorem dyadic_trimmed_supply_low_poly : ∃ C:ℕ,∀ H L B j:ℕ,∀ I:Finset ℕ,∀ R:ℕ→ℕ,
    3≤H→0<j→1000≤B→5∣B→
    (∀ q∈I,q.Prime∧q≤H∧R q≤Nat.log q B)→
    j≤Nat.log 2 B-R 2→(∀ q∈I,1<q^(Nat.log q B-R q+1))→
    2*(∑ q∈I,q^R q)<L→
    2*(C+160000*(L+1)^2+2*max H 8+1000)+3≤(B/2^j)/2→
    ∃ F:Finset ℕ,F.card≤1 ∧
      (∀ k∈F,(B+4)/5<2^j*k∧2^j*k<B∧Even (2^j*k)∧
        (∀ q∈I,2≤q→¬q∣k)∧
        2^j*k∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
        2^j*k∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))) ∧
      (∀ x:ZMod 2,∃ T⊆F,(∑ k∈T,(k:ZMod 2)⁻¹)=x) := by
  obtain ⟨C,hC⟩:=polynomial_large_prime_tags
  refine ⟨C,?_⟩
  intro H L B j I R hH hj hB h5 hP hjn hh hL hscale
  obtain ⟨Q,hcard,hQ⟩:=hC H L (B/2^j/2) (by omega)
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


#print axioms actual_trimmed_supply_poly
#print axioms actual_trimmed_supply_low_poly
#print axioms dyadic_trimmed_supply_poly
#print axioms dyadic_trimmed_supply_low_poly
end Erdos287.FreeLayerLift
