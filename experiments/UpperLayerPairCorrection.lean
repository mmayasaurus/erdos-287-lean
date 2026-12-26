import PowerLayerCompactPool
import DescendingPowerProtection
import PairDigitBudget
open scoped BigOperators
namespace Erdos287

/-- A sufficiently dense cofactor layer supports every digit by
exactly two selected cofactors, rather than a large compact pool.
Arbitrary blocking subtracts from the available count. -/
theorem dense_layer_pair_correction (M p j:ℕ) [Fact p.Prime]
    (hj:j≤Nat.log p M) (hodd:2<p) (C F:Finset ℕ)
    (hC:∀ c∈C,0<c ∧ c.Coprime p ∧ p^j*c≤M)
    (hinj:Set.InjOn (fun c:ℕ=>(c:ZMod p)) C)
    (hsize:p+1+2*F.card<2*C.card) :
    ∀ N:ℤ,(p:ℤ)^(Nat.log p M-j)∣N→
      ∃ S⊆C\F,S.card=2 ∧
        (p:ℤ)^(Nat.log p M-j+1)∣N-(∑ c∈S,Nat.lcmUpto M/(p^j*c):ℕ) := by
  classical
  have hp:Nat.Prime p:=Fact.out
  have hsub:C\F⊆C:=Finset.sdiff_subset
  obtain ⟨hinj',_⟩:=layer_normalized_injective M p j hj (C\F)
    (fun c hc=>hC c (hsub hc)) (hinj.mono hsub)
  have hcard:C.card≤(C\F).card+F.card:=by
    have h:=Finset.card_sdiff_add_card_inter (s:=C) (t:=F)
    have h':=Finset.card_le_card (Finset.inter_subset_right : C∩F⊆F)
    omega
  intro N hN
  obtain ⟨x,hx⟩:=hN
  let r:ℕ:=(x%p).toNat
  have hp':(0:ℤ)<p:=by exact_mod_cast hp.pos
  have hr0:0≤x%p:=Int.emod_nonneg _ hp'.ne'
  have hr:r<p:=by
    have hh:=Int.emod_lt_of_pos x hp'
    exact_mod_cast (show (r:ℤ)<p by dsimp [r]; rwa [Int.toNat_of_nonneg hr0])
  obtain ⟨S,hS,hSc,hs,_⟩:=pair_digit_budget p hp hodd (C\F)
    (fun c=>(Nat.lcmUpto M/(p^j*c))/p^(Nat.log p M-j)) (Nat.lcmUpto M)
    hinj' (by omega) (fun c hc=>(Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) r hr
  let y:ℕ:=∑ c∈S,(Nat.lcmUpto M/(p^j*c))/p^(Nat.log p M-j)
  have hys:y%p=r:=hs
  have hmod:(p:ℤ)∣x-(y:ℤ) := by
    apply Int.modEq_iff_dvd.mp
    symm
    change x%(p:ℤ)=(y:ℤ)%p
    rw [←Int.natCast_mod,hys]
    exact (Int.toNat_of_nonneg hr0).symm
  have hsum:=power_layer_sum_scale M p j hj S (fun c hc=>hC c (hsub (hS hc)))
  have hsum':((∑ c∈S,Nat.lcmUpto M/(p^j*c):ℕ):ℤ)=(p:ℤ)^(Nat.log p M-j)*(y:ℤ) := by exact_mod_cast hsum
  exact ⟨S,hS,hSc,clear_next_prime_digit p (Nat.log p M-j) N _ x y hx hsum' hmod⟩
#print axioms dense_layer_pair_correction
end Erdos287
