import CompactLowTrimNeighborBudget
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem actual_tag_hi_bound (p X:ℕ) (hp:p.Prime) (h3:3≤p):
    X/p≤2*actualTagHi p X+2 := by
  by_cases h:p=3
  · subst p;simp [actualTagHi];omega
  by_cases h5:p=5
  · subst p;simp [actualTagHi];omega
  simp [actualTagHi,h,h5]
  omega

theorem actual_trimmed_supply : ∀ H L:ℕ,∃ C:ℕ,∀ B p j:ℕ,∀ I:Finset ℕ,∀ R:ℕ→ℕ,
    p.Prime→3≤p→p≤H→0<j→1000≤B→5∣B→
    (∀ q∈I,q.Prime∧q≤H∧R q≤Nat.log q B)→
    j≤Nat.log p B-R p→(∀ q∈I,max p 8<q^(Nat.log q B-R q+1))→
    2*I.card<L→(∀ q∈I,q^R q≤p^j)→
    2*(C+2*max H 8+1000)+3≤(B/p^j)/p→
    ∃ F:Finset ℕ,F.card≤(deepBase p).card ∧
      (∀ k∈F,(B+4)/5<p^j*k∧p^j*k<B∧Even (p^j*k)∧
        (∀ q∈I,p≤q→¬q∣k)∧
        p^j*k∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
        p^j*k∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) := by
  intro H L
  obtain ⟨C,hC⟩:=eventually_many_large_primes L
  refine ⟨C,?_⟩
  intro B p j I R hp h3 hpH hj hB h5 hP hjn hh hL hK hscale
  have hb:=actual_tag_hi_bound p (B/p^j) hp h3
  obtain ⟨Q,hcard,hQ⟩:=hC H (actualTagHi p (B/p^j)) (by omega)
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

theorem actual_trimmed_supply_low : ∀ H L:ℕ,∃ C:ℕ,∀ B p j:ℕ,∀ I:Finset ℕ,∀ R:ℕ→ℕ,
    p.Prime→3≤p→p≤H→0<j→1000≤B→5∣B→
    (∀ q∈I,q.Prime∧q≤H∧R q≤Nat.log q B)→
    j≤Nat.log p B-R p→(∀ q∈I,max p 8<q^(Nat.log q B-R q+1))→
    2*(∑ q∈I,q^R q)<L→
    2*(C+2*max H 8+1000)+3≤(B/p^j)/p→
    ∃ F:Finset ℕ,F.card≤(deepBase p).card ∧
      (∀ k∈F,(B+4)/5<p^j*k∧p^j*k<B∧Even (p^j*k)∧
        (∀ q∈I,p≤q→¬q∣k)∧
        p^j*k∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
        p^j*k∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) := by
  intro H L
  obtain ⟨C,hC⟩:=eventually_many_large_primes L
  refine ⟨C,?_⟩
  intro B p j I R hp h3 hpH hj hB h5 hP hjn hh hL hscale
  have hb:=actual_tag_hi_bound p (B/p^j) hp h3
  obtain ⟨Q,hcard,hQ⟩:=hC H (actualTagHi p (B/p^j)) (by omega)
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
#print axioms actual_tag_hi_bound
#print axioms actual_trimmed_supply
#print axioms actual_trimmed_supply_low
end Erdos287.FreeLayerLift
