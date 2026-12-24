module
public import AnchorMassChain
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

theorem anchor_greedy_step (a b : Nat) (hab : a+2≤b) :
    anchorGreedy a b = a :: anchorGreedy (a+2) b := by
  have hlen : (b-a+1)/2=((b-(a+2)+1)/2)+1 := by omega
  unfold anchorGreedy
  rw [hlen,List.range_succ_eq_map]
  simp [List.map_map,Function.comp_def,Nat.left_distrib]
  congr 1
  intro i hi
  omega

theorem anchor_greedy_feasible (a b : Nat) (hab : a≤b) :
    ∃ ys : List Nat, anchorGreedy a b=a::ys ∧ smallGaps (a::ys) ∧
      (a::ys).getLast (by simp)=b ∧ (∀ d∈a::ys,a≤d) := by
  by_cases h : b<a+2
  · have hcase : b=a ∨ b=a+1 := by omega
    rcases hcase with rfl|rfl
    · exact ⟨[],by simp [anchorGreedy],by trivial,by simp,by simp⟩
    · refine ⟨[a+1],?_,?_,by simp,by simp⟩
      · unfold anchorGreedy
        rw [show (a+1-a+1)/2=1 by omega]
        simp
      · simp [smallGaps]
  · have h2 : a+2≤b := by omega
    obtain ⟨ys,hy,hg,hl,hm⟩ := anchor_greedy_feasible (a+2) b h2
    refine ⟨(a+2)::ys, ?_, ?_, ?_, ?_⟩
    · rw [anchor_greedy_step a b h2,hy]
    · exact ⟨by omega,le_rfl,hg⟩
    · simpa using hl
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact le_rfl
      · exact (show a≤a+2 by omega).trans (hm d hd)
termination_by b-a
decreasing_by omega

/-- The segment minimum is actually attained among positive gap-two
paths, not merely a safe lower bound. -/
theorem anchor_min_attained (a b : Nat) (ha : 0<a) (hab : a≤b) :
    ∃ ys : List Nat, smallGaps (a::ys) ∧ (a::ys).getLast (by simp)=b ∧
      (∀ d∈a::ys,0<d) ∧ unitSum (a::ys)=anchorMinMass a b := by
  obtain ⟨ys,hy,hg,hl,hm⟩ := anchor_greedy_feasible a b hab
  exact ⟨ys,hg,hl,fun d hd=>ha.trans_le (hm d hd),hy ▸ anchor_greedy_mass a b⟩
#print axioms anchor_greedy_feasible
#print axioms anchor_min_attained
end Erdos287
