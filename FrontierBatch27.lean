module

public import FrontierBatch26

@[expose] public section

namespace Erdos287
def next27End := bridgeEnd 146672177 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next27Window : intervalExcluded (bridgeP 146672177 126) next27End :=
  interval_power 146672177 126 5 12111 3457
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verifiedThroughNext27 : intervalExcluded 2 next27End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext26 next27Window (by decide +kernel)

theorem gap_at_least_three_through_next27 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ next27End) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext27 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next27
end Erdos287
