module

public import FrontierBatch10

@[expose] public section

namespace Erdos287
def next11End := bridgeEnd 129983261 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next11Window : intervalExcluded (bridgeP 129983261 126) next11End :=
  interval_power 129983261 126 5 11402 3435
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verifiedThroughNext11 : intervalExcluded 2 next11End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext10 next11Window (by decide +kernel)

theorem gap_at_least_three_through_next11 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ next11End) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext11 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next11
end Erdos287
