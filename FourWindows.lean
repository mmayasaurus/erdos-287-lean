module

public import ThreeWindows
public import PowerCertificates

@[expose] public section


namespace Erdos287

def FourWindowsQ : Nat := 118882157
def FourWindowsH : Nat := FourWindowsQ^127
def FourWindowsP : Nat := 2*FourWindowsH+1
def FourWindowsEnd : Nat := 27*FourWindowsH/5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem FourWindowsPrimeQ :
    ∀ d, d ∣ FourWindowsQ → 1 < d → d < FourWindowsQ → False :=
  no_proper_divisor_by_trial FourWindowsQ 10904 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem FourWindowsPrimeP :
    ∀ d, d ∣ FourWindowsP → 1 < d → d < FourWindowsP → False :=
  no_proper_divisor_of_power_order FourWindowsQ 127 FourWindowsP 2 3500
    (by decide) (by decide +kernel) (by decide +kernel) FourWindowsPrimeQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem FourWindowsChecks :
    FourWindowsP ≤ end3 + 1 ∧ end3 < FourWindowsEnd ∧ FourWindowsEnd < 3*FourWindowsP ∧
    FourWindowsEnd < 6*FourWindowsH ∧ 0 < (FourWindowsP-1)/64 ∧
    FourWindowsEnd ≤ 173*((FourWindowsP-1)/64) := by decide +kernel

theorem no_unit_sum_in_four_windows (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hlo : p ≤ M) (hhi : M ≤ FourWindowsEnd)
    (hlen : 2 ≤ xs.length) (hpos : ∀ d ∈ xs, 1 < d)
    (he : unitSum xs = 1) : ¬smallGaps xs := by
  by_cases hM : M ≤ end3
  · exact no_unit_sum_in_three_windows xs M hm hlo hM hlen hpos he
  · intro hg
    obtain ⟨hm', hu⟩ := List.max?_eq_some_iff.mp hm
    have hp' : FourWindowsP ≤ M := Nat.le_trans FourWindowsChecks.1 (by omega)
    exact certified_window_power FourWindowsQ FourWindowsH FourWindowsP FourWindowsEnd 126
      rfl rfl (by decide) (by decide +kernel)
      FourWindowsPrimeQ FourWindowsPrimeP FourWindowsChecks.2.2.2.1 FourWindowsChecks.2.2.1
      FourWindowsChecks.2.2.2.2.1 FourWindowsChecks.2.2.2.2.2 xs M
      ⟨hlen, hpos, hg, (unitSum_one_iff xs (fun d hd => Nat.lt_trans (by decide) (hpos d hd))).mp he⟩
      hm' hu hp' hhi

#print axioms no_unit_sum_in_four_windows
end Erdos287
