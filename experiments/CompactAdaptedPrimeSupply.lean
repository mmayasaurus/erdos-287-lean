import CompactAdaptedBoundedSupply
import CompactLogShallowCofactor
import CompactPrimeDeepSupply
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
theorem adapted_family_prime_supply (H L:ℕ) (e:ℕ→ℕ) (K:Finset ℕ)
    (hH:5≤H) (hL:0<L)
    (hK:K.card≤4) (A:ℕ)
    (hSupply:∀ p r v:ℕ, p∈oddFamily H→0<r→0<v→2*(A+2*max H 8)+3≤p^(r-1)→
      ∃ F:Finset ℕ,F.card≤(deepBase p).card ∧
        (∀ k∈F,Even k∧20*p^r≤100*k∧100*k≤94*p^r∧
            k.factorization 2≤Nat.log 2 (max p 8)∧(∀ q∈oddFamily H,p≤q→¬q∣k)∧v*k∉K) ∧
        (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x))
    (hbig:∀ p∈oddFamily H,2*(A+2*max H 8)+3≤p^L):
    ∃ F:AdaptedMenuFamily H L (max (Nat.log 2 (H^L)) (Nat.log 2 (max H 8))) e K,F.cap≤max (max 3 (lowerSevenFamily H).cap) ((oddFamily H).sup (fun p=>(deepBase p).card)) := by
  let I:=oddFamily H
  let C:=max (max 3 (lowerSevenFamily H).cap) (I.sup (fun p=>(deepBase p).card))
  have hP:∀ q∈I,q.Prime∧3≤q∧q≤H:=by
    intro q hq
    exact oddFamily_props H q hq
  let V:=max (Nat.log 2 (H^L)) (Nat.log 2 (max H 8))
  have hex:∀ p∈I,∀ i<e p,∃ F:Finset ℕ,F.card≤C ∧ (∀ k∈F,
      20*p^(i+1)≤100*k∧100*k≤94*p^(i+1)∧(Even k∨(i=0∧k=1))∧
      k.factorization 2≤V ∧ (∀ q∈I,p≤q→¬q∣k) ∧
      (i+1>L→p^(e p-i)*k∉K)) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) ∧ (i+1≤L→F=shallowMenu H p (i+1)):=by
    intro p hp i hi
    by_cases h:i+1≤L
    · obtain ⟨hc,hk,hfull⟩:=shallow_cofactor_menu_log H p (i+1) L hp (by omega) h
      refine ⟨shallowMenu H p (i+1),hc.trans (le_max_left _ _),?_,hfull,fun _=>rfl⟩
      intro k hh
      obtain ⟨hl,hhi,hpar,hv,hnd⟩:=hk k hh
      refine ⟨hl,hhi,?_,hv.trans (le_max_left _ _),fun q hq hpq=>hnd q (hP q hq).1 hpq,fun hf=>by omega⟩
      rcases hpar with hpar|⟨he,hk⟩
      · exact Or.inl hpar
      · exact Or.inr ⟨by omega,hk⟩
    · have hp':=(oddFamily_props H p hp).1
      have hbound:p^L≤p^((i+1)-1):=Nat.pow_le_pow_right hp'.pos (by omega)
      obtain ⟨F,hc,hk,hfull⟩:=hSupply p (i+1) (p^(e p-i)) hp (by omega)
        (pow_pos hp'.pos _) ((hbig p hp).trans hbound)
      have hsup:(deepBase p).card≤I.sup (fun p=>(deepBase p).card):=Finset.le_sup (f:=fun p=>(deepBase p).card) hp
      refine ⟨F,hc.trans (hsup.trans (le_max_right _ _)),?_,hfull,fun hc=>False.elim (h hc)⟩
      intro k hh
      obtain ⟨hev,hl,hhi,hv,hnd,havoid⟩:=hk k hh
      have hpH: p≤H:=(oddFamily_props H p hp).2.2
      exact ⟨hl,hhi,Or.inl hev,hv.trans ((Nat.log_mono_right (max_le_max hpH le_rfl)).trans (le_max_right _ _)),hnd,fun _=>havoid⟩
  classical
  let menu:ℕ→ℕ→Finset ℕ:=fun p i=>if h:p∈I∧i<e p then Classical.choose (hex p h.1 i h.2) else ∅
  refine ⟨⟨C,menu,?_⟩,le_rfl⟩
  intro p hp i hi
  simp only [menu,dif_pos (show p∈I∧i<e p from ⟨hp,hi⟩)]
  exact Classical.choose_spec (hex p hp i hi)

#print axioms adapted_family_prime_supply
end Erdos287.FreeLayerLift
