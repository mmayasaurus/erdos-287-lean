module

public import FrontierBatch39
public import LadderWindow

@[expose] public section

namespace Erdos287
def next40End := bridgeEnd 159762257 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next40Window : intervalExcluded (bridgeP 159762257 126) next40End :=
  interval_power_ladder 159762257 126 2 12640 3472 28
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verifiedThroughNext40 : intervalExcluded 2 next40End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext39 next40Window (by decide +kernel)

theorem gap_at_least_three_through_next40 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ next40End) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext40 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next40
end Erdos287
