module

public import Multiplier8Window
public import LadderWindow

@[expose] public section

namespace Erdos287
def next46End := bridgeEnd 93830999 130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next46Window : intervalExcluded (bridgeP 93830999 130) next46End :=
  interval_power_ladder 93830999 130 7 9687 3481 27
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verifiedThroughNext46 : intervalExcluded 2 next46End :=
  intervalExcluded_join _ _ _ _ verifiedThroughMult8 next46Window (by decide +kernel)

theorem gap_at_least_three_through_next46 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ next46End) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext46 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next46
end Erdos287
