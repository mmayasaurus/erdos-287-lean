import CompactShallowCofactor
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
structure AdaptedMenuFamily (H L V:ℕ) (e:ℕ→ℕ) (K:Finset ℕ) where
  cap : ℕ
  menu : ℕ→ℕ→Finset ℕ
  props : ∀ p∈oddFamily H,∀ i<e p,
    (menu p i).card≤cap ∧ (∀ k∈menu p i,
      20*p^(i+1)≤100*k∧100*k≤94*p^(i+1)∧(Even k∨(i=0∧k=1))∧
      k.factorization 2≤V ∧ (∀ q∈oddFamily H,p≤q→¬q∣k) ∧
      (i+1>L→p^(e p-i)*k∉K)) ∧
      (∀ x:ZMod p,∃ T⊆menu p i,(∑ k∈T,(k:ZMod p)⁻¹)=x) ∧ (i+1≤L→menu p i=shallowMenu H p (i+1))

theorem adapted_family_supply (H L:ℕ) (e:ℕ→ℕ) (K:Finset ℕ)
    (hH:5≤H) (hL:0<L)
    (hbig:∀ p∈oddFamily H,200*((deepBase p).card*K.card+1)*(2*(∏ q∈oddFamily H,q))+200≤p^L):
    Nonempty (AdaptedMenuFamily H L (max (H^L) (max H 8)) e K) := by
  let I:=oddFamily H
  let M:=∏ q∈I,q
  let C:=max (max 3 (lowerSevenFamily H).cap) (I.sup (fun p=>(deepBase p).card))
  have hP:∀ q∈I,q.Prime∧3≤q∧q∣M:=by
    intro q hq
    obtain ⟨hp,h3,_⟩:=oddFamily_props H q hq
    exact ⟨hp,h3,Finset.dvd_prod_of_mem id hq⟩
  have hM:0<M:=Finset.prod_pos (fun q hq=>(hP q hq).1.pos)
  let V:=max (H^L) (max H 8)
  have hex:∀ p∈I,∀ i<e p,∃ F:Finset ℕ,F.card≤C ∧ (∀ k∈F,
      20*p^(i+1)≤100*k∧100*k≤94*p^(i+1)∧(Even k∨(i=0∧k=1))∧
      k.factorization 2≤V ∧ (∀ q∈I,p≤q→¬q∣k) ∧
      (i+1>L→p^(e p-i)*k∉K)) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) ∧ (i+1≤L→F=shallowMenu H p (i+1)):=by
    intro p hp i hi
    by_cases h:i+1≤L
    · obtain ⟨hc,hk,hfull⟩:=shallow_cofactor_menu H p (i+1) L hp (by omega) h
      refine ⟨shallowMenu H p (i+1),hc.trans (le_max_left _ _),?_,hfull,fun _=>rfl⟩
      intro k hh
      obtain ⟨hl,hhi,hpar,hv,hnd⟩:=hk k hh
      refine ⟨hl,hhi,?_,hv.trans (le_max_left _ _),fun q hq hpq=>hnd q (hP q hq).1 hpq,fun hf=>by omega⟩
      rcases hpar with hpar|⟨he,hk⟩
      · exact Or.inl hpar
      · exact Or.inr ⟨by omega,hk⟩
    · have hp':=(oddFamily_props H p hp).1
      have hbound:p^L≤p^((i+1)-1):=Nat.pow_le_pow_right hp'.pos (by omega)
      obtain ⟨F,hc,hk,hfull⟩:=deep_cofactor_menu p (i+1) (p^(e p-i)) M I K hp' hp (hP p hp).2.1 (by omega)
        (pow_pos hp'.pos _) hM hP ((hbig p hp).trans hbound)
      have hsup:(deepBase p).card≤I.sup (fun p=>(deepBase p).card):=Finset.le_sup (f:=fun p=>(deepBase p).card) hp
      refine ⟨F,hc.trans (hsup.trans (le_max_right _ _)),?_,hfull,fun hc=>False.elim (h hc)⟩
      intro k hh
      obtain ⟨hev,hl,hhi,hv,hnd,havoid⟩:=hk k hh
      have hpH: p≤H:=(oddFamily_props H p hp).2.2
      exact ⟨hl,hhi,Or.inl hev,hv.trans (by dsimp [V];omega),hnd,fun _=>havoid⟩
  classical
  let menu:ℕ→ℕ→Finset ℕ:=fun p i=>if h:p∈I∧i<e p then Classical.choose (hex p h.1 i h.2) else ∅
  refine ⟨⟨C,menu,?_⟩⟩
  intro p hp i hi
  simp only [menu,dif_pos (show p∈I∧i<e p from ⟨hp,hi⟩)]
  exact Classical.choose_spec (hex p hp i hi)

#print axioms adapted_family_supply
end Erdos287.FreeLayerLift
