import CompactDemandGridCircularFormula
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def circularReach (p:ℕ) (A:Finset (ZMod p)) (ell:ZMod p→ℕ) (a:ZMod p):ℕ :=
  A.sup (fun b=>ell b-(a-b).val)

def circularVariableLength (p:ℕ) (A:Finset (ZMod p)) (ell:ZMod p→ℕ) (a:ZMod p):ℕ :=
  min (circularTruncatedGap p A p a) (circularReach p A ell a)

theorem variable_blocks_lower (p:ℕ) [NeZero p] (A:Finset (ZMod p)) (ell:ZMod p→ℕ)
    (hEll:∀ a∈A,ell a≤p):
    (∑ a∈A,circularVariableLength p A ell a)≤
      (A.biUnion (fun a=>circularForwardBlock p a (ell a))).card := by
  classical
  let L:=circularVariableLength p A ell
  have hgap:∀ a∈A,L a≤p:=by
    intro a ha
    exact (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
  have hsep:∀ a∈A,∀ b∈A,a≠b→L a≤(b-a).val:=by
    intro a ha b hb hn
    exact (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨b,Finset.mem_erase.mpr ⟨hn.symm,hb⟩,rfl⟩)))
  have hd:(↑A:Set (ZMod p)).PairwiseDisjoint (fun a=>circularForwardBlock p a (L a)):=by
    intro a ha b hb hn
    exact circular_block_disjoint p a b (L a) (L b) (hgap a ha) (hgap b hb) hn
      (hsep a ha b hb hn) (hsep b hb a ha hn.symm)
  have hs:A.biUnion (fun a=>circularForwardBlock p a (L a))⊆
      A.biUnion (fun a=>circularForwardBlock p a (ell a)):=by
    intro z hz
    obtain ⟨a,ha,hz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hz
    have hj':j<L a:=Finset.mem_range.mp hj
    have hjr:j<circularReach p A ell a:=hj'.trans_le (min_le_right _ _)
    obtain ⟨b,hb,hbmax⟩:=Finset.exists_max_image A (fun b=>ell b-(a-b).val) ⟨a,ha⟩
    have hreach:circularReach p A ell a≤ell b-(a-b).val:=Finset.sup_le (fun c hc=>hbmax c hc)
    have hjb:(a-b).val+j<ell b:=by omega
    apply Finset.mem_biUnion.mpr
    refine ⟨b,hb,Finset.mem_image.mpr ⟨(a-b).val+j,Finset.mem_range.mpr hjb,?_⟩⟩
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
    ring
  have hc:(A.biUnion (fun a=>circularForwardBlock p a (L a))).card=∑ a∈A,L a:=by
    rw [Finset.card_biUnion hd]
    exact Finset.sum_congr rfl (fun a ha=>circular_block_card p a (L a) (hgap a ha))
  rw [←hc]
  exact Finset.card_le_card hs

#print axioms variable_blocks_lower
end Erdos287
