import CompactBoundedDeepCofactor
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
noncomputable def shallowMenu (H p r:ℕ):Finset ℕ := if 7≤p then (lowerSevenFamily H).bandK p r else tinyMenu p r

theorem shallow_cofactor_menu (H p r L:ℕ) (hp:p∈oddFamily H) (hr:0<r) (hrL:r≤L):
    (shallowMenu H p r).card≤max 3 (lowerSevenFamily H).cap ∧
      (∀ k∈shallowMenu H p r,20*p^r≤100*k∧100*k≤94*p^r∧
          (Even k∨(r=1∧k=1))∧k.factorization 2≤H^L∧
          (∀ q:ℕ,q.Prime→p≤q→¬q∣k)) ∧
      (∀ x:ZMod p,∃ T⊆shallowMenu H p r,(∑ k∈T,(k:ZMod p)⁻¹)=x) := by
  have hp' := oddFamily_props H p hp
  have hpow:p^r≤H^L:= (Nat.pow_le_pow_left hp'.2.2 _).trans (Nat.pow_le_pow_right (by omega) hrL)
  have hv:∀ k:ℕ,0<k→k≤p^r→k.factorization 2≤H^L:=by
    intro k hpos hk
    have hpw:2^(k.factorization 2)∣k:=(Nat.Prime.pow_dvd_iff_le_factorization (by decide:Nat.Prime 2) hpos.ne').mpr le_rfl
    have hle:=Nat.le_of_dvd hpos hpw
    have hh:=Nat.lt_two_pow_self (n:=k.factorization 2)
    omega
  by_cases h7:7≤p
  · let F:=lowerSevenFamily H
    have hpF:p∈F.primes:=oddFamily_large H p hp h7
    have hh:=F.bandK_props p r hpF hr
    simp only [shallowMenu,if_pos h7]
    refine ⟨hh.1.trans (le_max_right _ _),?_,F.bandK_cover p r hpF hr⟩
    intro k hk
    obtain ⟨hev,hl,hhi,hnd⟩:=hh.2 k hk
    have hpos:0<k:=by have :=pow_pos hp'.1.pos r;omega
    exact ⟨by omega,hhi,Or.inl hev,hv k hpos (by omega),hnd⟩
  · have hs:=oddFamily_small H p hp h7
    obtain ⟨hc,hk,hfull⟩:=tinyMenu_props p r hs hr
    simp only [shallowMenu,if_neg h7]
    refine ⟨hc.trans (le_max_left _ _),?_,hfull⟩
    intro k hh
    obtain ⟨hl,hhi,hev,hnd⟩:=hk k hh
    have hpos:0<k:=by have :=pow_pos hp'.1.pos r;omega
    exact ⟨hl,hhi,hev,hv k hpos (by omega),hnd⟩

#print axioms shallow_cofactor_menu
end Erdos287.FreeLayerLift
