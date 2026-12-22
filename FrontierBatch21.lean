module

public import FrontierBatch20

@[expose] public section

namespace Erdos287
def next21End := bridgeEnd 140256491 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next21Window : intervalExcluded (bridgeP 140256491 126) next21End :=
  interval_power 140256491 126 5 11843 3449
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verifiedThroughNext21 : intervalExcluded 2 next21End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext20 next21Window (by decide +kernel)

theorem gap_at_least_three_through_next21 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ next21End) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext21 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next21
end Erdos287
