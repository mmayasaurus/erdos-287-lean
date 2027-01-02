import FinishFromEarlierBridge
import SloanJoin0420
import PeerHighWindow28
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
/-- The original numerical prefix, all 57 earlier bridge rows, the
5077 Sloan suffix rows, Wandy's independently replayed extension, and
the twenty-eight newly certified windows are joined without any interval
coverage hypothesis. -/
theorem complete_continuous_high28 : intervalExcluded 2 peerHigh28U :=
  peerHigh28Joined (sloan_full_prefix_from_earlier_bridge SloanJoin0420)

theorem gap_at_least_three_high28 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ peerHigh28U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact complete_continuous_high28 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms complete_continuous_high28
#print axioms gap_at_least_three_high28
end Erdos287
