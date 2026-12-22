module

public import FrontierBatch38
public import LadderWindow

@[expose] public section

namespace Erdos287
def next39End := bridgeEnd 158523539 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next39Window : intervalExcluded (bridgeP 158523539 126) next39End :=
  interval_power_ladder 158523539 126 11 12591 3471 28
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verifiedThroughNext39 : intervalExcluded 2 next39End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext38 next39Window (by decide +kernel)

theorem gap_at_least_three_through_next39 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ next39End) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext39 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next39
end Erdos287
