module

public import FourWindows
public import PowerCertificates

@[expose] public section


namespace Erdos287

def FiveWindowsQ : Nat := 67894289
def FiveWindowsH : Nat := FiveWindowsQ^131
def FiveWindowsP : Nat := 2*FiveWindowsH+1
def FiveWindowsEnd : Nat := 27*FiveWindowsH/5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem FiveWindowsPrimeQ :
    ∀ d, d ∣ FiveWindowsQ → 1 < d → d < FiveWindowsQ → False :=
  no_proper_divisor_by_trial FiveWindowsQ 8240 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem FiveWindowsPrimeP :
    ∀ d, d ∣ FiveWindowsP → 1 < d → d < FiveWindowsP → False :=
  no_proper_divisor_of_power_order FiveWindowsQ 131 FiveWindowsP 2 3500
    (by decide) (by decide +kernel) (by decide +kernel) FiveWindowsPrimeQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem FiveWindowsChecks :
    FiveWindowsP ≤ FourWindowsEnd + 1 ∧ FourWindowsEnd < FiveWindowsEnd ∧ FiveWindowsEnd < 3*FiveWindowsP ∧
    FiveWindowsEnd < 6*FiveWindowsH ∧ 0 < (FiveWindowsP-1)/64 ∧
    FiveWindowsEnd ≤ 173*((FiveWindowsP-1)/64) := by decide +kernel

theorem no_unit_sum_in_five_windows (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hlo : p ≤ M) (hhi : M ≤ FiveWindowsEnd)
    (hlen : 2 ≤ xs.length) (hpos : ∀ d ∈ xs, 1 < d)
    (he : unitSum xs = 1) : ¬smallGaps xs := by
  by_cases hM : M ≤ FourWindowsEnd
  · exact no_unit_sum_in_four_windows xs M hm hlo hM hlen hpos he
  · intro hg
    obtain ⟨hm', hu⟩ := List.max?_eq_some_iff.mp hm
    have hp' : FiveWindowsP ≤ M := Nat.le_trans FiveWindowsChecks.1 (by omega)
    exact certified_window_power FiveWindowsQ FiveWindowsH FiveWindowsP FiveWindowsEnd 130
      rfl rfl (by decide) (by decide +kernel)
      FiveWindowsPrimeQ FiveWindowsPrimeP FiveWindowsChecks.2.2.2.1 FiveWindowsChecks.2.2.1
      FiveWindowsChecks.2.2.2.2.1 FiveWindowsChecks.2.2.2.2.2 xs M
      ⟨hlen, hpos, hg, (unitSum_one_iff xs (fun d hd => Nat.lt_trans (by decide) (hpos d hd))).mp he⟩
      hm' hu hp' hhi

#print axioms no_unit_sum_in_five_windows
end Erdos287
