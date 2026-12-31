import XingCarrierCharge
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 300000

/-- A site is charged disjoint consecutive integer intervals up to its largest active base. -/
theorem carrier_segments_bound (A:Finset ℕ) (prev:ℕ→ℕ) (B:ℕ)
    (hprev:∀ a∈A,prev a≤a)
    (hsep:∀ a∈A,∀ b∈A,a<b→a≤prev b)
    (hB:∀ a∈A,a≤B):
    (∑ a∈A,(a^2-prev a^2))≤B^2 := by
  classical
  let I:=fun a:ℕ=>Finset.Ico (prev a^2) (a^2)
  have hd:(↑A:Set ℕ).PairwiseDisjoint I:=by
    intro a ha b hb hn
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx':prev a^2≤x ∧ x<a^2:=Finset.mem_Ico.mp hx
    have hy':prev b^2≤x ∧ x<b^2:=Finset.mem_Ico.mp hy
    rcases lt_or_gt_of_ne hn with h|h
    · have hle:=Nat.pow_le_pow_left (hsep a ha b hb h) 2
      omega
    · have hle:=Nat.pow_le_pow_left (hsep b hb a ha h) 2
      omega
  have hs:A.biUnion I⊆Finset.range (B^2):=by
    intro x hx
    obtain ⟨a,ha,hx⟩:=Finset.mem_biUnion.mp hx
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hx).2.trans_le (Nat.pow_le_pow_left (hB a ha) 2))
  have hc: (A.biUnion I).card=∑ a∈A,(a^2-prev a^2):=by
    rw [Finset.card_biUnion hd]
    apply Finset.sum_congr rfl
    intro a ha
    simp [I,Nat.card_Ico]
  rw [←hc,←Finset.card_range (B^2)]
  exact Finset.card_le_card hs

#print axioms carrier_segments_bound
end Erdos287
