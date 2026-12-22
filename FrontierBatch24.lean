module

public import FrontierBatch23

@[expose] public section

namespace Erdos287
def next24End := bridgeEnd 143420429 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next24Window : intervalExcluded (bridgeP 143420429 126) next24End :=
  interval_power 143420429 126 2 11976 3453
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verifiedThroughNext24 : intervalExcluded 2 next24End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext23 next24Window (by decide +kernel)

theorem gap_at_least_three_through_next24 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ next24End) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext24 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next24
end Erdos287
