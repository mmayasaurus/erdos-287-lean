import CompactDemandGridVariableBlocks
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem variable_blocks_exact (p:ℕ) [NeZero p] (A:Finset (ZMod p)) (ell:ZMod p→ℕ)
    (hEll:∀ a∈A,ell a≤p):
    (A.biUnion (fun a=>circularForwardBlock p a (ell a))).card =
      ∑ a∈A,circularVariableLength p A ell a := by
  classical
  apply le_antisymm ?_ (variable_blocks_lower p A ell hEll)
  have hs:A.biUnion (fun a=>circularForwardBlock p a (ell a))⊆
      A.biUnion (fun a=>circularForwardBlock p a (circularVariableLength p A ell a)):=by
    intro z hz
    obtain ⟨a,ha,hz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨h,hh,rfl⟩:=Finset.mem_image.mp hz
    let z:ZMod p:=a+(h:ZMod p)
    obtain ⟨d,hd,hmin⟩:=Finset.exists_min_image A (fun d=>(z-d).val) ⟨a,ha⟩
    let k:ℕ:=(z-d).val
    have hka:k≤h:=by
      have he:(z-a)=(h:ZMod p):=by dsimp [z];ring
      have hh' :=hmin a ha
      change k≤(z-a).val at hh'
      rw [he,ZMod.val_natCast,Nat.mod_eq_of_lt ((Finset.mem_range.mp hh).trans_le (hEll a ha))] at hh'
      exact hh'
    have hkp:k<p:=hka.trans_lt ((Finset.mem_range.mp hh).trans_le (hEll a ha))
    have hkGap:k<circularTruncatedGap p A p d:=by
      by_contra! hn
      have hm:=Finset.min'_mem (insert p ((A.erase d).image (fun b=>(b-d).val))) (Finset.insert_nonempty _ _)
      change circularTruncatedGap p A p d∈_ at hm
      rcases Finset.mem_insert.mp hm with he|he
      · omega
      · obtain ⟨e,he,heq⟩:=Finset.mem_image.mp he
        have hne:e≠d:=(Finset.mem_erase.mp he).1
        have heA:e∈A:=(Finset.mem_erase.mp he).2
        have hepos:0<(e-d).val:=by
          by_contra! hz
          have hc:=ZMod.natCast_zmod_val (e-d)
          rw [show (e-d).val=0 by omega,Nat.cast_zero] at hc
          exact hne (sub_eq_zero.mp hc.symm)
        have hdval:((k:ℕ):ZMod p)=z-d:=ZMod.natCast_zmod_val (z-d)
        have hcast:((k-(e-d).val:ℕ):ZMod p)=z-e:=by
          rw [Nat.cast_sub (by omega),hdval,ZMod.natCast_zmod_val]
          ring
        have hv:=congrArg ZMod.val hcast
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega:k-(e-d).val<p)] at hv
        have hmin':=hmin e heA
        change k≤(z-e).val at hmin'
        omega
    have hda:(d-a).val=h-k:=by
      have hc:((h-k:ℕ):ZMod p)=d-a:=by
        rw [Nat.cast_sub hka,show (k:ZMod p)=z-d from ZMod.natCast_zmod_val (z-d)]
        dsimp [z]
        ring
      have hv:=congrArg ZMod.val hc
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by have := (Finset.mem_range.mp hh).trans_le (hEll a ha);omega:h-k<p)] at hv
      exact hv.symm
    have hreach:ell a-(d-a).val≤circularReach p A ell d:=Finset.le_sup (f:=fun b=>ell b-(d-b).val) ha
    have hkReach:k<circularReach p A ell d:=by
      rw [hda] at hreach
      have :=Finset.mem_range.mp hh
      omega
    apply Finset.mem_biUnion.mpr
    refine ⟨d,hd,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (lt_min hkGap hkReach),?_⟩⟩
    change d+(k:ZMod p)=z
    rw [show (k:ZMod p)=z-d from ZMod.natCast_zmod_val (z-d)]
    ring
  calc
    _≤(A.biUnion (fun a=>circularForwardBlock p a (circularVariableLength p A ell a))).card:=Finset.card_le_card hs
    _≤∑ a∈A,(circularForwardBlock p a (circularVariableLength p A ell a)).card:=Finset.card_biUnion_le
    _=∑ a∈A,circularVariableLength p A ell a:=by
      apply Finset.sum_congr rfl
      intro a ha
      exact circular_block_card p a _ ((min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _)))

#print axioms variable_blocks_exact
end Erdos287
