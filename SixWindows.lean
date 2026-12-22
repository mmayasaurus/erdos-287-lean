module

public import FiveWindows
public import PowerCertificates

@[expose] public section


namespace Erdos287

def SixWindowsQ : Nat := 68405789
def SixWindowsH : Nat := SixWindowsQ^131
def SixWindowsP : Nat := 2*SixWindowsH+1
def SixWindowsEnd : Nat := 27*SixWindowsH/5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem SixWindowsPrimeQ :
    ∀ d, d ∣ SixWindowsQ → 1 < d → d < SixWindowsQ → False :=
  no_proper_divisor_by_trial SixWindowsQ 8271 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem SixWindowsPrimeP :
    ∀ d, d ∣ SixWindowsP → 1 < d → d < SixWindowsP → False :=
  no_proper_divisor_of_power_order SixWindowsQ 131 SixWindowsP 2 3500
    (by decide) (by decide +kernel) (by decide +kernel) SixWindowsPrimeQ
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem SixWindowsChecks :
    SixWindowsP ≤ FiveWindowsEnd + 1 ∧ FiveWindowsEnd < SixWindowsEnd ∧ SixWindowsEnd < 3*SixWindowsP ∧
    SixWindowsEnd < 6*SixWindowsH ∧ 0 < (SixWindowsP-1)/64 ∧
    SixWindowsEnd ≤ 173*((SixWindowsP-1)/64) := by decide +kernel

theorem no_unit_sum_in_six_windows (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hlo : p ≤ M) (hhi : M ≤ SixWindowsEnd)
    (hlen : 2 ≤ xs.length) (hpos : ∀ d ∈ xs, 1 < d)
    (he : unitSum xs = 1) : ¬smallGaps xs := by
  by_cases hM : M ≤ FiveWindowsEnd
  · exact no_unit_sum_in_five_windows xs M hm hlo hM hlen hpos he
  · intro hg
    obtain ⟨hm', hu⟩ := List.max?_eq_some_iff.mp hm
    have hp' : SixWindowsP ≤ M := Nat.le_trans SixWindowsChecks.1 (by omega)
    exact certified_window_power SixWindowsQ SixWindowsH SixWindowsP SixWindowsEnd 130
      rfl rfl (by decide) (by decide +kernel)
      SixWindowsPrimeQ SixWindowsPrimeP SixWindowsChecks.2.2.2.1 SixWindowsChecks.2.2.1
      SixWindowsChecks.2.2.2.2.1 SixWindowsChecks.2.2.2.2.2 xs M
      ⟨hlen, hpos, hg, (unitSum_one_iff xs (fun d hd => Nat.lt_trans (by decide) (hpos d hd))).mp he⟩
      hm' hu hp' hhi

#print axioms no_unit_sum_in_six_windows
end Erdos287
