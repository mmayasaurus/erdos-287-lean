module
public import OMAComplete10309
public import OMAMaxTight
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem omaCompleteMaxTight : intervalExcluded 2 omaMaxTightU :=
  omaMaxTightJoin (by change intervalExcluded 2 omaU10309; exact omaComplete10309)
theorem gap_at_least_three_oma_max_tight (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ omaMaxTightU) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact omaCompleteMaxTight xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms gap_at_least_three_oma_max_tight
end Erdos287
