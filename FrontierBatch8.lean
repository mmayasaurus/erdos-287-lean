module

public import FrontierNext3
public import FrontierCert4
public import FrontierCert5
public import FrontierCert6
public import FrontierCert7
public import FrontierCert8

@[expose] public section

namespace Erdos287
theorem verifiedThroughNext4 : intervalExcluded 2 next4End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext3 next4Window (by decide +kernel)
theorem verifiedThroughNext5 : intervalExcluded 2 next5End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext4 next5Window (by decide +kernel)
theorem verifiedThroughNext6 : intervalExcluded 2 next6End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext5 next6Window (by decide +kernel)
theorem verifiedThroughNext7 : intervalExcluded 2 next7End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext6 next7Window (by decide +kernel)
theorem verifiedThroughNext8 : intervalExcluded 2 next8End :=
  intervalExcluded_join _ _ _ _ verifiedThroughNext7 next8Window (by decide +kernel)
theorem gap_at_least_three_through_next8 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ next8End) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughNext8 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms gap_at_least_three_through_next8
end Erdos287
