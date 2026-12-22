module

public import Chain
public import ThirdPrime

@[expose] public section


namespace Erdos287
theorem no_unit_sum_in_three_windows (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hlo : p ≤ M) (hhi : M ≤ end3)
    (hlen : 2 ≤ xs.length) (hpos : ∀ d ∈ xs, 1 < d)
    (he : unitSum xs = 1) : ¬smallGaps xs := by
  by_cases hM : M ≤ end2
  · exact no_unit_sum_in_two_windows xs M hm hlo hM hlen hpos he
  · intro hg
    obtain ⟨hm', hu⟩ := List.max?_eq_some_iff.mp hm
    have hp3 : p3 ≤ M := Nat.le_trans third_window_checks.1 (by omega)
    exact certified_window q3 h3pow p3 end3 rfl rfl (by decide) (by decide +kernel)
      q3_no_proper_divisor p3_no_proper_divisor third_window_checks.2.2.2.1
      third_window_checks.2.2.1 third_window_checks.2.2.2.2.1
      third_window_checks.2.2.2.2.2 xs M
      ⟨hlen, hpos, hg, (unitSum_one_iff xs (fun d hd => Nat.lt_trans (by decide) (hpos d hd))).mp he⟩
      hm' hu hp3 hhi

#print axioms no_unit_sum_in_three_windows
end Erdos287
