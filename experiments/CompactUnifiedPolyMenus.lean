import CompactPolynomialMenus
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem actual_all_supply_poly : ∃ C:ℕ,∀ H L B p j:ℕ,∀ I:Finset ℕ,∀ R:ℕ→ℕ,
    p.Prime→3≤H→p≤H→0<j→1000≤B→5∣B→
    (∀ q∈I,q.Prime∧q≤H∧R q≤Nat.log q B)→
    j≤Nat.log p B-R p→(∀ q∈I,max p 8<q^(Nat.log q B-R q+1))→
    2*I.card<L→(∀ q∈I,q^R q≤p^j)→
    2*(C+160000*(L+1)^2+2*max H 8+1000)+3≤(B/p^j)/p→
    ∃ F:Finset ℕ,F.card≤max 1 (deepBase p).card ∧
      (∀ k∈F,(B+4)/5<p^j*k∧p^j*k<B∧Even (p^j*k)∧
        (∀ q∈I,p≤q→¬q∣k)∧
        p^j*k∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
        p^j*k∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) := by
  obtain ⟨C,hC⟩:=actual_trimmed_supply_poly
  obtain ⟨D,hD⟩:=dyadic_trimmed_supply_poly
  refine ⟨max C D,?_⟩
  intro H L B p j I R hp hH hpH hj hB h5 hP hjn hh hL hK hscale
  by_cases he:p=2
  · subst p
    obtain ⟨F,hFc,hF,hfull⟩:=hD H L B j I R hH hj hB h5 hP hjn (fun q hq=>by have :=hh q hq;omega) hL hK (by omega)
    exact ⟨F,hFc.trans (le_max_left _ _),hF,hfull⟩
  · have h3:3≤p:=by have :=hp.two_le;omega
    obtain ⟨F,hFc,hF,hfull⟩:=hC H L B p j I R hp h3 hpH hj hB h5 hP hjn hh hL hK (by omega)
    exact ⟨F,hFc.trans (le_max_right _ _),hF,hfull⟩

theorem actual_all_supply_low_poly : ∃ C:ℕ,∀ H L B p j:ℕ,∀ I:Finset ℕ,∀ R:ℕ→ℕ,
    p.Prime→3≤H→p≤H→0<j→1000≤B→5∣B→
    (∀ q∈I,q.Prime∧q≤H∧R q≤Nat.log q B)→
    j≤Nat.log p B-R p→(∀ q∈I,max p 8<q^(Nat.log q B-R q+1))→
    2*(∑ q∈I,q^R q)<L→
    2*(C+160000*(L+1)^2+2*max H 8+1000)+3≤(B/p^j)/p→
    ∃ F:Finset ℕ,F.card≤max 1 (deepBase p).card ∧
      (∀ k∈F,(B+4)/5<p^j*k∧p^j*k<B∧Even (p^j*k)∧
        (∀ q∈I,p≤q→¬q∣k)∧
        p^j*k∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
        p^j*k∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) := by
  obtain ⟨C,hC⟩:=actual_trimmed_supply_low_poly
  obtain ⟨D,hD⟩:=dyadic_trimmed_supply_low_poly
  refine ⟨max C D,?_⟩
  intro H L B p j I R hp hH hpH hj hB h5 hP hjn hh hL hscale
  by_cases he:p=2
  · subst p
    obtain ⟨F,hFc,hF,hfull⟩:=hD H L B j I R hH hj hB h5 hP hjn (fun q hq=>by have :=hh q hq;omega) hL (by omega)
    exact ⟨F,hFc.trans (le_max_left _ _),hF,hfull⟩
  · have h3:3≤p:=by have :=hp.two_le;omega
    obtain ⟨F,hFc,hF,hfull⟩:=hC H L B p j I R hp h3 hpH hj hB h5 hP hjn hh hL (by omega)
    exact ⟨F,hFc.trans (le_max_right _ _),hF,hfull⟩

#print axioms actual_all_supply_poly
#print axioms actual_all_supply_low_poly
end Erdos287.FreeLayerLift
