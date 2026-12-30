import CompactAdaptedBoundedSupply
import CompactLogShallowCofactor
import CompactPrimeDeepSupply
import CompactOldAnchorAvoid
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
theorem adapted_family_rowwise_supply (H:ℕ) (e:ℕ→ℕ) (K:Finset ℕ)
    (hH:5≤H)
    (hOld:∀ p∈oddFamily H,∀ i<e p,∀ k∈shallowMenu H p (i+1),p^(e p-i)*k∉K)
    (hK:K.card≤4) (A:ℕ)
    (hSupply:∀ p r v:ℕ, p∈oddFamily H→0<r→0<v→2*(A+2*max H 8)+3≤p^(r-1)→
      ∃ F:Finset ℕ,F.card≤(deepBase p).card ∧
        (∀ k∈F,Even k∧20*p^r≤100*k∧100*k≤94*p^r∧
            k.factorization 2≤Nat.log 2 (max p 8)∧(∀ q∈oddFamily H,p≤q→¬q∣k)∧v*k∉K) ∧
        (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x))
:
    ∃ F:AdaptedMenuFamily H 1 (max (Nat.log 2 (H*(2*(A+2*max H 8)+3))) (Nat.log 2 (max H 8))) e K,F.cap≤max (max 3 (lowerSevenFamily H).cap) ((oddFamily H).sup (fun p=>(deepBase p).card)) := by
  let I:=oddFamily H
  let C:=max (max 3 (lowerSevenFamily H).cap) (I.sup (fun p=>(deepBase p).card))
  have hP:∀ q∈I,q.Prime∧3≤q∧q≤H:=by
    intro q hq
    exact oddFamily_props H q hq
  let T:=2*(A+2*max H 8)+3
  let V:=max (Nat.log 2 (H*T)) (Nat.log 2 (max H 8))
  have hex:∀ p∈I,∀ i<e p,∃ F:Finset ℕ,F.card≤C ∧ (∀ k∈F,
      20*p^(i+1)≤100*k∧100*k≤94*p^(i+1)∧(Even k∨(i=0∧k=1))∧
      k.factorization 2≤V ∧ (∀ q∈I,p≤q→¬q∣k) ∧
      (i+1>1→p^(e p-i)*k∉K)) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) ∧ (i+1≤1→F=shallowMenu H p (i+1)):=by
    intro p hp i hi
    by_cases h:p^i<T
    · obtain ⟨hc,hk,hfull⟩:=shallow_cofactor_menu_log H p (i+1) (i+1) hp (by omega) le_rfl
      refine ⟨shallowMenu H p (i+1),hc.trans (le_max_left _ _),?_,hfull,fun _=>rfl⟩
      intro k hh
      obtain ⟨hl,hhi,hpar,hv,hnd⟩:=hk k hh
      have hpow:p^(i+1)≤H*T:=by
        rw [pow_succ]
        exact Nat.mul_le_mul h.le (hP p hp).2.2 |>.trans_eq (Nat.mul_comm _ _)
      have hval:k.factorization 2≤Nat.log 2 (H*T):=by
        have hpos:0<k:=by have :=pow_pos (hP p hp).1.pos (i+1);omega
        have hd:2^(k.factorization 2)∣k:=(Nat.Prime.pow_dvd_iff_le_factorization (by decide:Nat.Prime 2) hpos.ne').mpr le_rfl
        exact Nat.le_log_of_pow_le (by decide:1<2) ((Nat.le_of_dvd hpos hd).trans ((show k≤p^(i+1) by omega).trans hpow))
      refine ⟨hl,hhi,?_,hval.trans (le_max_left _ _),fun q hq hpq=>hnd q (hP q hq).1 hpq,fun _=>hOld p hp i hi k hh⟩
      rcases hpar with hpar|⟨he,hk⟩
      · exact Or.inl hpar
      · exact Or.inr ⟨by omega,hk⟩
    · have hp':=(oddFamily_props H p hp).1
      have hbound:T≤p^((i+1)-1):=by simpa using Nat.le_of_not_gt h
      obtain ⟨F,hc,hk,hfull⟩:=hSupply p (i+1) (p^(e p-i)) hp (by omega)
        (pow_pos hp'.pos _) hbound
      have hsup:(deepBase p).card≤I.sup (fun p=>(deepBase p).card):=Finset.le_sup (f:=fun p=>(deepBase p).card) hp
      refine ⟨F,hc.trans (hsup.trans (le_max_right _ _)),?_,hfull,fun hc=>False.elim (h (by
        have hi0:i=0:=by omega
        rw [hi0,pow_zero]
        dsimp [T]
        omega))⟩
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

#print axioms adapted_family_rowwise_supply
end Erdos287.FreeLayerLift
