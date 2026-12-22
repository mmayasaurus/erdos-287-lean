module

public import Multiplier12Window
public import LadderWindow

@[expose] public section

namespace Erdos287
def next52End := bridgeEnd 44093321 136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next52Window : intervalExcluded (bridgeP 44093321 136) next52End :=
  interval_power_ladder 44093321 136 2 6641 3490 26
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verifiedThroughNext52 : intervalExcluded 2 next52End :=
  intervalExcluded_join _ _ _ _ verifiedThroughMult12 next52Window (by decide +kernel)

theorem gap_at_least_three_through_next52 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ next52End) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext52 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next52
end Erdos287
