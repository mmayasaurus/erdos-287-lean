import CompactEightFull
import CompactSmallPeriodAnchor
import CompactAdaptedRowwiseSupply
import CompactAnchorValuationCap
open scoped BigOperators
namespace Erdos287.FreeLayerLift
open AdaptedMenuFamily
set_option maxHeartbeats 0

theorem oddFamily_mono {H H':ℕ} (h:H≤H'):oddFamily H⊆oddFamily H':=by
  intro p hp
  obtain ⟨hp',h3,hpH⟩:=oddFamily_props H p hp
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpH.trans h,hp'⟩,h3⟩

theorem constant_period_family_supply (H D A B:ℕ) (e:ℕ→ℕ)
    (hD:1000≤D) (hH:5≤H) (hB:1000≤B)
    (hlo:∀ p∈oddFamily H,94*p^(e p+1)<100*B)
    (hhi:∀ p∈oddFamily H,100*B<99*p^(e p+1))
    (hpos:∀ p∈oddFamily H,0<e p)
    (hper3:12∣e 3+1) (hper5:12∣e 5+1)
    (hperq3:∀ q∈oddFamily D,q-1∣e 3+1)
    (hperq5:∀ q∈oddFamily D,q-1∣e 5+1)
    (hFull:∀ p≥D,∀ hp:p.Prime,∀ r:ℕ,0<r→∀ x:ZMod p,∃ T⊆eightMenu p r,(∑ k∈T,(k:ZMod p)⁻¹)=x)
    (hSupply:∀ p r v:ℕ, p∈oddFamily H→0<r→0<v→2*(A+2*max H 8)+3≤p^(r-1)→
      ∃ F:Finset ℕ,F.card≤(deepBase p).card ∧
        (∀ k∈F,Even k∧20*p^r≤100*k∧100*k≤94*p^r∧
          k.factorization 2≤Nat.log 2 (max p 8)∧(∀ q∈oddFamily H,p≤q→¬q∣k)∧v*k∉anchorSet e) ∧
        (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x)):
    let T:=2*(A+2*max H 8)+3
    let V:=max (Nat.log 2 (H*T)) (Nat.log 2 (8*H+8))
    let C:=max H (max (max 3 (lowerSevenFamily H).cap) ((oddFamily H).sup (fun p=>(deepBase p).card)))
    ∃ F:AdaptedMenuFamily H 0 V e (anchorSet e), F.cap≤C ∧
      ∀ p∈oddFamily H,∀ i<e p,∀ k∈F.menu p i,Even k∨p=3∨p=5 := by
  dsimp only
  let I:=oddFamily H
  let T:=2*(A+2*max H 8)+3
  let V:=max (Nat.log 2 (H*T)) (Nat.log 2 (8*H+8))
  let C:=max H (max (max 3 (lowerSevenFamily H).cap) (I.sup (fun p=>(deepBase p).card)))
  let J:=oddFamily (min H D)
  have hJ:J⊆I:=oddFamily_mono (min_le_left _ _)
  have hJD:J⊆oddFamily D:=oddFamily_mono (min_le_right _ _)
  have h3:3∈J:=Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,by decide⟩,by decide⟩
  have h5:5∈J:=Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,by decide⟩,by decide⟩
  have hex:∀ p∈I,∀ i<e p,∃ F:Finset ℕ,F.card≤C ∧ (∀ k∈F,
      20*p^(i+1)≤100*k∧100*k≤94*p^(i+1)∧(Even k∨(i=0∧k=1))∧
      k.factorization 2≤V ∧ (∀ q∈I,p≤q→¬q∣k) ∧ (i+1>0→p^(e p-i)*k∉anchorSet e)) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) ∧
      (∀ k∈F,Even k∨p=3∨p=5):=by
    intro p hp i hi
    obtain ⟨hp',hp3,hpH⟩:=oddFamily_props H p hp
    by_cases hd:D≤p
    · obtain ⟨hc,hk⟩:=eight_menu_props p (i+1) hp' (hD.trans hd) (by omega)
      refine ⟨eightMenu p (i+1),hc.trans (hpH.trans (le_max_left _ _)),?_,hFull p hd hp' (i+1) (by omega),?_⟩
      · intro k hh
        obtain ⟨h8,hl,hu,hv,hnd⟩:=hk k hh
        have he:Even k:=even_iff_two_dvd.mpr (dvd_trans (by decide:2∣8) h8)
        refine ⟨hl,hu,Or.inl he,hv.trans ((Nat.log_mono_right (by omega:8*p≤8*H+8)).trans (le_max_right _ _)),fun q hq hpq=>hnd q (oddFamily_props H q hq).1 hpq,?_⟩
        intro _ ha
        have hdiv:8∣p^(e p-i)*k:=dvd_mul_of_dvd_right h8 _
        exact anchor_not_eight e hper3 hper5 _ ha hdiv
      · intro k hk'
        exact Or.inl (even_iff_two_dvd.mpr (dvd_trans (by decide:2∣8) (hk k hk').1))
    · by_cases hs:p^i<T
      · obtain ⟨hc,hk,hfull⟩:=shallow_cofactor_menu_log H p (i+1) (i+1) hp (by omega) le_rfl
        have hsmall:p∈J:=Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp'⟩,hp3⟩
        refine ⟨shallowMenu H p (i+1),hc.trans ((le_max_left _ _).trans (le_max_right _ _)),?_,hfull,?_⟩
        · intro k hh
          obtain ⟨hl,hu,hpar,hv,hnd⟩:=hk k hh
          have hpw:p^(i+1)≤H*T:=by rw [pow_succ];exact Nat.mul_le_mul hs.le hpH |>.trans_eq (Nat.mul_comm _ _)
          have hval:k.factorization 2≤Nat.log 2 (H*T):=by
            have hpos:0<k:=by have :=pow_pos hp'.pos (i+1);omega
            have hd:2^(k.factorization 2)∣k:=(Nat.Prime.pow_dvd_iff_le_factorization (by decide:Nat.Prime 2) hpos.ne').mpr le_rfl
            exact Nat.le_log_of_pow_le (by decide:1<2) ((Nat.le_of_dvd hpos hd).trans ((show k≤p^(i+1) by omega).trans hpw))
          refine ⟨hl,hu,?_,hval.trans (le_max_left _ _),fun q hq hpq=>hnd q (oddFamily_props H q hq).1 hpq,?_⟩
          · rcases hpar with hpar|⟨he,hk⟩
            · exact Or.inl hpar
            · exact Or.inr ⟨by omega,hk⟩
          · intro _
            -- For large shallow primes, anchor divisibility is excluded by the constant period.
            by_cases h7:7≤p
            · intro ha
              have hpd:p∣p^(e p-i)*k:=dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
              have h3a:=prime_anchor_avoid 3 p (e 3) (Or.inl rfl) hp' h7 (hperq3 p (hJD hsmall))
              have h5a:=prime_anchor_avoid 5 p (e 5) (Or.inr rfl) hp' h7 (hperq5 p (hJD hsmall))
              simp [anchorSet] at ha
              rcases ha with ha|ha|ha|ha
              · exact h3a.2 (ha ▸ hpd)
              · exact h3a.1 (ha ▸ hpd)
              · exact h5a.2 (ha ▸ hpd)
              · exact h5a.1 (ha ▸ hpd)
            · apply old_row_avoids_anchors_small_period (min H D) B p e hsmall h3 h5
                (fun q hq=>hlo q (hJ hq)) (fun q hq=>hhi q (hJ hq)) hB (fun q hq=>hpos q (hJ hq))
                hper3 hper5 (fun q hq=>hperq3 q (hJD hq)) (fun q hq=>hperq5 q (hJD hq))
              · rw [oddRow,if_neg h7]
                apply Finset.mem_biUnion.mpr
                exact ⟨i,Finset.mem_range.mpr hi,Finset.mem_image.mpr ⟨k,by simpa [shallowMenu,h7] using hh,rfl⟩⟩
              · exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
        · intro k hh
          obtain ⟨_,_,hpar,_⟩:=hk k hh
          rcases hpar with he|⟨_,hk1⟩
          · exact Or.inl he
          · by_cases h7:7≤p
            · rw [shallowMenu,if_pos h7,hk1] at hh
              have hev:=((lowerSevenFamily H).bandK_props p (i+1) (oddFamily_large H p hp h7) (by omega)).2 1 hh
              exact False.elim ((by decide:¬Even 1) hev.1)
            · exact Or.inr (oddFamily_small H p hp h7)
      · have hbound:T≤p^((i+1)-1):=by simpa using Nat.le_of_not_gt hs
        obtain ⟨F,hc,hk,hfull⟩:=hSupply p (i+1) (p^(e p-i)) hp (by omega) (pow_pos hp'.pos _) hbound
        have hsup:(deepBase p).card≤I.sup (fun p=>(deepBase p).card):=Finset.le_sup (f:=fun p=>(deepBase p).card) hp
        refine ⟨F,hc.trans (hsup.trans ((le_max_right _ _).trans (le_max_right _ _))),?_,hfull,fun k hh=>Or.inl (hk k hh).1⟩
        intro k hh
        obtain ⟨hev,hl,hu,hv,hnd,havoid⟩:=hk k hh
        exact ⟨hl,hu,Or.inl hev,hv.trans ((Nat.log_mono_right (by omega:max p 8≤8*H+8)).trans (le_max_right _ _)),hnd,fun _=>havoid⟩
  classical
  let menu:ℕ→ℕ→Finset ℕ:=fun p i=>if h:p∈I∧i<e p then Classical.choose (hex p h.1 i h.2) else ∅
  have hmenu:∀ p (hp:p∈I) i (hi:i<e p),menu p i=Classical.choose (hex p hp i hi):=by intro p hp i hi;simp [menu,hp,hi]
  let F:AdaptedMenuFamily H 0 V e (anchorSet e):=⟨C,menu,by
    intro p hp i hi
    rw [hmenu p hp i hi]
    obtain ⟨hc,hk,hfull,hpar⟩:=Classical.choose_spec (hex p hp i hi)
    exact ⟨hc,hk,hfull,fun h=>False.elim (by omega)⟩⟩
  refine ⟨F,le_rfl,?_⟩
  intro p hp i hi k hk
  have hh: k∈menu p i:=hk
  rw [hmenu p hp i hi] at hh
  exact (Classical.choose_spec (hex p hp i hi)).2.2.2 k hh

#print axioms constant_period_family_supply
end Erdos287.FreeLayerLift
