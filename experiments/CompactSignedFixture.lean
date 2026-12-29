import CompactSignedPole
import CompactPacketFixture
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem signed13 : packetOK 350 1600 13 2 {3,9} := by decide +kernel
theorem signed127 : packetOK 350 1600 127 1 {4,6,11} := by decide +kernel
theorem sign349 : markedOK 350 1600 349 1 4 := by decide +kernel
theorem sign761a : markedOK 350 1600 761 1 1 := by decide +kernel
theorem sign761b : markedOK 350 1600 761 1 2 := by decide +kernel

theorem signed13_strict : signedOK 350 1600 13 2 {3} {7} := by decide +kernel
theorem signed13_positive_alone : ∃ J∈(markedPool 350 1600 13 2).powerset,
    3∈J ∧ 13∣(∑ j∈J,(markedPool 350 1600 13 2).lcm id/j) := by
  refine ⟨{3,4,7,8},by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem signed13_propagation (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hD:¬169∣(gridMass S).den) (h3:507∈S):1183∈S := by
  by_contra h7
  apply hD
  have hs:∀ n∈S,350≤n∧n≤1600:=fun n hn=>Finset.mem_Icc.mp (hS hn)
  have hh:=signed_select S 350 1600 13 2 {3} {7} (by decide) (by decide) (by decide) hs signed13_strict
  apply hh
  · intro k hk
    simp at hk
    subst k
    simpa using h3
  · intro k hk
    simp at hk
    subst k
    simpa using h7
#print axioms signed13_positive_alone
#print axioms signed13_propagation

-- A four-prime cascade: the mask containing 9 forces 3 absent;
-- ruling out 3 then forces the adjacent 127 carrier.
theorem four_base_cascade (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    169∣(gridMass S).den∨127∣(gridMass S).den∨349∣(gridMass S).den∨761∣(gridMass S).den := by
  by_contra! h
  have hs:∀ n∈S,350≤n∧n≤1600:=fun n hn=>Finset.mem_Icc.mp (hS hn)
  have hn1:1396∉S:=by
    intro hh
    exact h.2.2.1 (by simpa using (marked_select S 350 1600 349 1 4
      (by decide) (by decide) (by decide) (by decide) (by decide) hs sign349 (by simpa using hh)))
  have hn2:761∉S:=by
    intro hh
    exact h.2.2.2 (by simpa using (marked_select S 350 1600 761 1 1
      (by decide) (by decide) (by decide) (by decide) (by decide) hs sign761a (by simpa using hh)))
  have hn3:1522∉S:=by
    intro hh
    exact h.2.2.2 (by simpa using (marked_select S 350 1600 761 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide) hs sign761b (by simpa using hh)))
  have h1:1397∈S:=(hg.2.2 1396 (by decide) (by decide)).resolve_left hn1
  have h2:762∈S:=(hg.2.2 761 (by decide) (by decide)).resolve_left hn2
  have h3:1521∈S:=(hg.2.2 1521 (by decide) (by decide)).resolve_right hn3
  have hn4:507∉S:=by
    intro hh
    apply h.1
    have hsel:∀ k∈({3,9}:Finset ℕ),13^2*k∈S:=by
      intro k hk
      simp at hk
      rcases hk with rfl|rfl
      · simpa using hh
      · simpa using h3
    exact packet_select S 350 1600 13 2 {3,9} (by decide) (by decide) (by decide) hs signed13 hsel
  have h4:508∈S:=(hg.2.2 507 (by decide) (by decide)).resolve_left hn4
  apply h.2.1
  have hsel:∀ k∈({4,6,11}:Finset ℕ),127^1*k∈S:=by
    intro k hk
    simp at hk
    rcases hk with rfl|rfl|rfl
    · simpa using h4
    · simpa using h2
    · simpa using h1
  simpa using packet_select S 350 1600 127 1 {4,6,11} (by decide) (by decide) (by decide) hs signed127 hsel
#print axioms four_base_cascade
end Erdos287.CompactPole
