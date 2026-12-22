module

public import LowerBatch190
public import SevenWindows

@[expose] public section

namespace Erdos287
theorem sevenAsInterval : intervalExcluded p SevenWindowsEnd := by
  intro xs M hx hm hmax hlo hhi
  rcases hx with ⟨hlen,hpos,hgap,hsum⟩
  exact no_unit_sum_in_seven_windows xs M (List.max?_eq_some_iff.mpr ⟨hm,hmax⟩) hlo hhi
    hlen hpos ((unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mpr hsum) hgap

theorem bridgeToSeven :
    intervalExcluded (bridgeP 112660451 118) SevenWindowsEnd :=
  intervalExcluded_join _ (bridgeEnd 2309693 160) _ _ lowerChain189 sevenAsInterval
    (by decide +kernel)

theorem no_unit_sum_in_bridged_interval (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hlo : bridgeP 112660451 118 ≤ M) (hhi : M ≤ SevenWindowsEnd)
    (hlen : 2 ≤ xs.length) (hpos : ∀ d ∈ xs, 1 < d)
    (he : unitSum xs = 1) : ¬smallGaps xs := by
  intro hg
  obtain ⟨hm',hu⟩ := List.max?_eq_some_iff.mp hm
  exact bridgeToSeven xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hm' hu hlo hhi

#print axioms no_unit_sum_in_bridged_interval
end Erdos287
