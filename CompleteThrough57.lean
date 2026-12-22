module

public import CompleteThrough56
public import FiftyseventhJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem completeThrough57 : intervalExcluded 2 fiftyseventhU :=
  fiftyseventhJoin completeThrough46

theorem gap_at_least_three_through_57 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ fiftyseventhU) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact completeThrough57 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms gap_at_least_three_through_57
end Erdos287
