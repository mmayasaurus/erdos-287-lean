module

public import FrontierBatch46
public import LadderWindow

@[expose] public section

namespace Erdos287
def next47End := bridgeEnd 168536477 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next47Window : intervalExcluded (bridgeP 168536477 126) next47End :=
  interval_power_ladder 168536477 126 2 12983 3482 28
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verifiedThroughNext47 : intervalExcluded 2 next47End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext46 next47Window (by decide +kernel)

theorem gap_at_least_three_through_next47 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ next47End) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext47 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next47
end Erdos287
