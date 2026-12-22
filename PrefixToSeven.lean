module

public import PrefixBatch227
public import LowerToSeven

@[expose] public section

namespace Erdos287
theorem prefixToSeven :
    intervalExcluded (bridgeP 24875141 118) SevenWindowsEnd :=
  intervalExcluded_join _ (bridgeEnd 2210591 150) _ _ prefixChain226 bridgeToSeven
    (by decide +kernel)

theorem no_unit_sum_in_extended_bridged_interval (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hlo : bridgeP 24875141 118 ≤ M) (hhi : M ≤ SevenWindowsEnd)
    (hlen : 2 ≤ xs.length) (hpos : ∀ d ∈ xs, 1 < d)
    (he : unitSum xs = 1) : ¬smallGaps xs := by
  intro hg
  obtain ⟨hm',hu⟩ := List.max?_eq_some_iff.mp hm
  exact prefixToSeven xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hm' hu hlo hhi

#print axioms no_unit_sum_in_extended_bridged_interval
end Erdos287
