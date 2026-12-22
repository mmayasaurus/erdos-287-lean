module

public import SixWindows
public import PowerCertificates

@[expose] public section


namespace Erdos287

def SevenWindowsQ : Nat := 68899289
def SevenWindowsH : Nat := SevenWindowsQ^131
def SevenWindowsP : Nat := 2*SevenWindowsH+1
def SevenWindowsEnd : Nat := 27*SevenWindowsH/5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem SevenWindowsPrimeQ :
    ∀ d, d ∣ SevenWindowsQ → 1 < d → d < SevenWindowsQ → False :=
  no_proper_divisor_by_trial SevenWindowsQ 8301 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem SevenWindowsPrimeP :
    ∀ d, d ∣ SevenWindowsP → 1 < d → d < SevenWindowsP → False :=
  no_proper_divisor_of_power_order SevenWindowsQ 131 SevenWindowsP 2 3500
    (by decide) (by decide +kernel) (by decide +kernel) SevenWindowsPrimeQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem SevenWindowsChecks :
    SevenWindowsP ≤ SixWindowsEnd + 1 ∧ SixWindowsEnd < SevenWindowsEnd ∧ SevenWindowsEnd < 3*SevenWindowsP ∧
    SevenWindowsEnd < 6*SevenWindowsH ∧ 0 < (SevenWindowsP-1)/64 ∧
    SevenWindowsEnd ≤ 173*((SevenWindowsP-1)/64) := by decide +kernel

theorem no_unit_sum_in_seven_windows (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hlo : p ≤ M) (hhi : M ≤ SevenWindowsEnd)
    (hlen : 2 ≤ xs.length) (hpos : ∀ d ∈ xs, 1 < d)
    (he : unitSum xs = 1) : ¬smallGaps xs := by
  by_cases hM : M ≤ SixWindowsEnd
  · exact no_unit_sum_in_six_windows xs M hm hlo hM hlen hpos he
  · intro hg
    obtain ⟨hm', hu⟩ := List.max?_eq_some_iff.mp hm
    have hp' : SevenWindowsP ≤ M := Nat.le_trans SevenWindowsChecks.1 (by omega)
    exact certified_window_power SevenWindowsQ SevenWindowsH SevenWindowsP SevenWindowsEnd 130
      rfl rfl (by decide) (by decide +kernel)
      SevenWindowsPrimeQ SevenWindowsPrimeP SevenWindowsChecks.2.2.2.1 SevenWindowsChecks.2.2.1
      SevenWindowsChecks.2.2.2.2.1 SevenWindowsChecks.2.2.2.2.2 xs M
      ⟨hlen, hpos, hg, (unitSum_one_iff xs (fun d hd => Nat.lt_trans (by decide) (hpos d hd))).mp he⟩
      hm' hu hp' hhi

#print axioms no_unit_sum_in_seven_windows
end Erdos287
