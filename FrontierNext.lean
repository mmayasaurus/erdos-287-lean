module

public import AllLowerJoined
public import BridgeCore

@[expose] public section


namespace Erdos287

def nextEnd := bridgeEnd 122538707 126

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nextWindow : intervalExcluded (bridgeP 122538707 126) nextEnd :=
  interval_power 122538707 126 5 11070 3500
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verifiedThroughNext : intervalExcluded 2 nextEnd :=
  intervalExcluded_join _ _ _ _ lowerJoinedThroughSeven nextWindow (by decide +kernel)

theorem gap_at_least_three_through_next (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ nextEnd) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next
end Erdos287
