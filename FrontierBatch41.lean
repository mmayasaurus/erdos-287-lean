module

public import FrontierBatch40
public import LadderWindow

@[expose] public section

namespace Erdos287
def next41End := bridgeEnd 40533509 136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next41Window : intervalExcluded (bridgeP 40533509 136) next41End :=
  interval_power_ladder 40533509 136 2 6367 3474 26
    (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem verifiedThroughNext41 : intervalExcluded 2 next41End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext40 next41Window (by decide +kernel)

theorem gap_at_least_three_through_next41 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ next41End) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext41 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next41
end Erdos287
