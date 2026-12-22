module

public import FrontierBatch29

@[expose] public section

namespace Erdos287
def next30End := bridgeEnd 150022559 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next30Window : intervalExcluded (bridgeP 150022559 126) next30End :=
  interval_power 150022559 126 13 12249 3461
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verifiedThroughNext30 : intervalExcluded 2 next30End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext29 next30Window (by decide +kernel)

theorem gap_at_least_three_through_next30 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ next30End) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext30 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next30
end Erdos287
