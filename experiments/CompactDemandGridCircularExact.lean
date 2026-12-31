import CompactDemandGridCircularBlocks
open scoped BigOperators Pointwise
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Exact union via nearest forward-predecessor blocks. -/
theorem circular_blocks_exact (p:ℕ) [NeZero p] (A:Finset (ZMod p)) (M:ℕ) (L:ZMod p→ℕ)
    (hM:M≤p) (hL:∀ a∈A,L a≤M)
    (hgap:∀ a∈A,∀ b∈A,a≠b→L a≤(b-a).val)
    (hnext:∀ a∈A,L a<M→∃ b∈A,b≠a ∧ (b-a).val=L a):
    (A+(Finset.range M).image (fun h:ℕ=>(h:ZMod p))).card=∑ a∈A,L a := by
  classical
  apply le_antisymm ?_ (circular_blocks_rank p A M L hM hL hgap)
  have hs:A+(Finset.range M).image (fun h:ℕ=>(h:ZMod p))⊆
      A.biUnion (fun a=>circularForwardBlock p a (L a)):=by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hz
    obtain ⟨h,hh,rfl⟩:=Finset.mem_image.mp hb
    let z:ZMod p:=a+(h:ZMod p)
    obtain ⟨d,hd,hmin⟩:=Finset.exists_min_image A (fun d=>(z-d).val) ⟨a,ha⟩
    let k:ℕ:=(z-d).val
    have hka:k≤h:=by
      have he:(z-a)=(h:ZMod p):=by dsimp [z];ring
      have hh' :=hmin a ha
      change k≤(z-a).val at hh'
      rw [he,ZMod.val_natCast,Nat.mod_eq_of_lt ((Finset.mem_range.mp hh).trans_le hM)] at hh'
      exact hh'
    have hkM:k<M:=hka.trans_lt (Finset.mem_range.mp hh)
    have hkL:k<L d:=by
      by_contra! hn
      obtain ⟨e,he,hne,heq⟩:=hnext d hd (hn.trans_lt hkM)
      have hLpos:0 < L d:=by
        by_contra! hzero
        have hval:(e-d).val=0:=by omega
        have hc:=ZMod.natCast_zmod_val (e-d)
        rw [hval,Nat.cast_zero] at hc
        exact hne (sub_eq_zero.mp hc.symm)
      have hdval:((k:ℕ):ZMod p)=z-d:=ZMod.natCast_zmod_val (z-d)
      have heval:((L d:ℕ):ZMod p)=e-d:=by rw [←heq,ZMod.natCast_zmod_val]
      have hcast:((k-L d:ℕ):ZMod p)=z-e:=by
        rw [Nat.cast_sub hn,hdval,heval]
        ring
      have hval:=congrArg ZMod.val hcast
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega:k-L d<p)] at hval
      have hh:=hmin e he
      change k≤(z-e).val at hh
      omega
    apply Finset.mem_biUnion.mpr
    refine ⟨d,hd,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hkL,?_⟩⟩
    change d+(k:ZMod p)=z
    rw [show (k:ZMod p)=z-d from ZMod.natCast_zmod_val (z-d)]
    ring
  calc
    _≤(A.biUnion (fun a=>circularForwardBlock p a (L a))).card:=Finset.card_le_card hs
    _≤∑ a∈A,(circularForwardBlock p a (L a)).card:=Finset.card_biUnion_le
    _=∑ a∈A,L a:=Finset.sum_congr rfl (fun a ha=>circular_block_card p a (L a) ((hL a ha).trans hM))

#print axioms circular_blocks_exact
end Erdos287
