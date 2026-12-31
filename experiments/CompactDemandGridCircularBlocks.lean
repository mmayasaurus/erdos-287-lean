import CompactDemandMultiGrid
open scoped BigOperators Pointwise
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def circularForwardBlock (p:ℕ) (a:ZMod p) (n:ℕ):Finset (ZMod p):=
  (Finset.range n).image (fun h:ℕ=>a+(h:ZMod p))

theorem circular_block_card (p:ℕ) [NeZero p] (a:ZMod p) (n:ℕ) (hn:n≤p):
    (circularForwardBlock p a n).card=n := by
  unfold circularForwardBlock
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj he
  have hcast:(i:ZMod p)=(j:ZMod p):=add_left_cancel he
  have h:=congrArg ZMod.val hcast
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ((Finset.mem_range.mp hi).trans_le hn),
    Nat.mod_eq_of_lt ((Finset.mem_range.mp hj).trans_le hn)] at h
  exact h

theorem circular_block_disjoint (p:ℕ) [NeZero p] (a b:ZMod p) (n m:ℕ)
    (hn:n≤p) (hm:m≤p) (hab:a≠b)
    (h1:n≤(b-a).val) (h2:m≤(a-b).val):
    Disjoint (circularForwardBlock p a n) (circularForwardBlock p b m) := by
  apply Finset.disjoint_left.mpr
  intro z hz1 hz2
  obtain ⟨i,hi,hir⟩:=Finset.mem_image.mp hz1
  obtain ⟨j,hj,hjr⟩:=Finset.mem_image.mp hz2
  have hi':i<n:=Finset.mem_range.mp hi
  have hj':j<m:=Finset.mem_range.mp hj
  have eq:a+(i:ZMod p)=b+(j:ZMod p):=hir.trans hjr.symm
  rcases le_total j i with hji|hij
  · have hd:(b-a)=((i-j:ℕ):ZMod p):=by rw [Nat.cast_sub hji];linear_combination -eq
    have h:=congrArg ZMod.val hd
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega:i-j<p)] at h
    omega
  · have hd:(a-b)=((j-i:ℕ):ZMod p):=by rw [Nat.cast_sub hij];linear_combination eq
    have h:=congrArg ZMod.val hd
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega:j-i<p)] at h
    omega

theorem circular_blocks_rank (p:ℕ) [NeZero p] (A:Finset (ZMod p)) (M:ℕ) (L:ZMod p→ℕ)
    (hM:M≤p) (hL:∀ a∈A,L a≤M)
    (hgap:∀ a∈A,∀ b∈A,a≠b→L a≤(b-a).val):
    (∑ a∈A,L a)≤(A+(Finset.range M).image (fun h:ℕ=>(h:ZMod p))).card := by
  classical
  have hd:(↑A:Set (ZMod p)).PairwiseDisjoint (fun a=>circularForwardBlock p a (L a)):=by
    intro a ha b hb hn
    exact circular_block_disjoint p a b (L a) (L b) ((hL a ha).trans hM) ((hL b hb).trans hM) hn
      (hgap a ha b hb hn) (hgap b hb a ha (Ne.symm hn))
  have hs:A.biUnion (fun a=>circularForwardBlock p a (L a))⊆A+(Finset.range M).image (fun h:ℕ=>(h:ZMod p)):=by
    intro r hr
    obtain ⟨a,ha,hr⟩:=Finset.mem_biUnion.mp hr
    obtain ⟨h,hh,rfl⟩:=Finset.mem_image.mp hr
    exact Finset.mem_add.mpr ⟨a,ha,_,Finset.mem_image.mpr ⟨h,Finset.mem_range.mpr ((Finset.mem_range.mp hh).trans_le (hL a ha)),rfl⟩,rfl⟩
  have hc: (A.biUnion (fun a=>circularForwardBlock p a (L a))).card=∑ a∈A,L a:=by
    rw [Finset.card_biUnion hd]
    exact Finset.sum_congr rfl (fun a ha=>circular_block_card p a (L a) ((hL a ha).trans hM))
  rw [←hc]
  exact Finset.card_le_card hs

#print axioms circular_block_card
#print axioms circular_block_disjoint
#print axioms circular_blocks_rank
end Erdos287
