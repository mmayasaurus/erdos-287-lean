module

public import FrontierBatch28

@[expose] public section

namespace Erdos287
def next29End := bridgeEnd 148914239 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next29Window : intervalExcluded (bridgeP 148914239 126) next29End :=
  interval_power 148914239 126 7 12204 3460
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verifiedThroughNext29 : intervalExcluded 2 next29End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext28 next29Window (by decide +kernel)

theorem gap_at_least_three_through_next29 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ next29End) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext29 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next29
end Erdos287
