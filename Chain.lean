module

public import Window
public import SecondPrime

@[expose] public section


namespace Erdos287

theorem second_exclusion_window (xs : List Nat) (M : Nat) (hc : Counterexample xs)
    (hm : M ∈ xs) (hu : ∀ d ∈ xs, d ≤ M)
    (hlo : p2 ≤ M) (hhi : M ≤ end2) : False :=
  certified_window q2 h2pow p2 end2 rfl rfl (by decide) (by decide +kernel)
    q2_no_proper_divisor p2_no_proper_divisor second_window_checks.2.2.2.1
    second_window_checks.2.2.1 second_window_checks.2.2.2.2.1
    second_window_checks.2.2.2.2.2 xs M hc hm hu hlo hhi

theorem no_unit_sum_in_two_windows (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hlo : p ≤ M) (hhi : M ≤ end2)
    (hlen : 2 ≤ xs.length) (hpos : ∀ d ∈ xs, 1 < d)
    (he : unitSum xs = 1) : ¬smallGaps xs := by
  by_cases hM : M ≤ lowerEnd
  · exact no_unit_sum_in_first_window xs M hm hlo hM hlen hpos he
  · intro hg
    obtain ⟨hm', hu⟩ := List.max?_eq_some_iff.mp hm
    have hp2 : p2 ≤ M := Nat.le_trans second_window_checks.1 (by omega)
    exact second_exclusion_window xs M
      ⟨hlen, hpos, hg, (unitSum_one_iff xs (fun d hd => Nat.lt_trans (by decide) (hpos d hd))).mp he⟩
      hm' hu hp2 hhi

#print axioms no_unit_sum_in_two_windows
end Erdos287
