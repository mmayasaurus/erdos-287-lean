module

public import FrontierBatch49
public import LadderWindow

@[expose] public section

namespace Erdos287
def next50End := bridgeEnd 96573437 130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next50Window : intervalExcluded (bridgeP 96573437 130) next50End :=
  interval_power_ladder 96573437 130 2 9828 3486 27
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verifiedThroughNext50 : intervalExcluded 2 next50End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext49 next50Window (by decide +kernel)

theorem gap_at_least_three_through_next50 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ next50End) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext50 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next50
end Erdos287
