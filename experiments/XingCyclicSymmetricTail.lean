import XingCyclicPositiveTail
import XingCyclicSignedTail
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Split the actual cyclic minor arcs into positive frequencies and their
negatives. The upper bound is twice the positive tail. -/
theorem xing_cyclic_symmetric_tail (Q K:ℕ) [NeZero Q] (S:Finset ℕ) (u:ℕ→ℝ)
    (hK:0<K)
    (B:ℝ)
    (hpos:(∑ t∈(Finset.univ:Finset (ZMod Q)).filter (fun t=>(K:ℤ)≤t.valMinAbs),
      ‖∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q)))‖)≤B):
    (∑ t∈(Finset.univ:Finset (ZMod Q)).filter (fun t=>K≤t.valMinAbs.natAbs),
      ‖∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q)))‖)≤2*B := by
  classical
  let F:Finset (ZMod Q):=Finset.univ.filter fun t=>(K:ℤ)≤t.valMinAbs
  let G:Finset (ZMod Q):=Finset.univ.filter fun t=>K≤t.valMinAbs.natAbs
  let w:ZMod Q→ℝ:=fun t=>‖∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q)))‖
  let N:=F.image Neg.neg
  have hG:G⊆F∪N:=by
    intro t ht
    have hb:K≤t.valMinAbs.natAbs:=(Finset.mem_filter.mp ht).2
    by_cases hp:0≤t.valMinAbs
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have he:((t.valMinAbs.natAbs:ℕ):ℤ)=t.valMinAbs:=Int.natAbs_of_nonneg hp
      exact (by exact_mod_cast hb : (K:ℤ)≤t.valMinAbs.natAbs).trans (le_of_eq he)
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_image.mpr
      refine ⟨-t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,neg_neg _⟩
      have hne:2*t.val≠Q:=by
        intro he
        have hh:0≤t.valMinAbs:= (ZMod.valMinAbs_nonneg_iff t).mpr (by omega)
        exact hp hh
      rw [ZMod.valMinAbs_neg_of_ne_half hne]
      have he:((t.valMinAbs.natAbs:ℕ):ℤ)=-t.valMinAbs:=by
        rw [Int.natCast_natAbs,abs_of_nonpos (by omega)]
      exact (by exact_mod_cast hb : (K:ℤ)≤t.valMinAbs.natAbs).trans (le_of_eq he)
  have hN:(∑ t∈N,w t)=∑ t∈F,w t:=by
    dsimp [N]
    rw [Finset.sum_image (fun a _ b _ hab=>neg_injective hab)]
    apply Finset.sum_congr rfl
    intro t ht
    exact xing_cyclic_weighted_neg Q S u t
  change (∑ t∈G,w t)≤2*B
  change (∑ t∈F,w t)≤B at hpos
  calc
    _≤∑ t∈F∪N,w t:=Finset.sum_le_sum_of_subset_of_nonneg hG (fun t _ _=>norm_nonneg _)
    _≤(∑ t∈F,w t)+(∑ t∈N,w t):=by
      have he:(∑ t∈F∪N,w t)+(∑ t∈F∩N,w t)=(∑ t∈F,w t)+(∑ t∈N,w t):=Finset.sum_union_inter
      have hn:0≤∑ t∈F∩N,w t:=Finset.sum_nonneg (fun t _=>norm_nonneg _)
      linarith
    _≤_:=by rw [hN];linarith

#print axioms xing_cyclic_symmetric_tail
end Erdos287
