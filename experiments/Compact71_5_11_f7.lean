module
public import ConditionalRowCompact
public import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def Compact71_5_11_f7Table (xs : List (Option Nat)) : CompactMass := fun r=>xs[r]?.getD none
def Compact71_5_11_f7T0 := [some 0,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
theorem Compact71_5_11_f7E0 : compactMass 71 []=Compact71_5_11_f7Table Compact71_5_11_f7T0 := by
  funext r
  by_cases h : r<71
  · interval_cases r <;> decide +kernel
  · have hn : Compact71_5_11_f7T0[r]?=none := List.getElem?_eq_none (by simp [Compact71_5_11_f7T0]; omega)
    simp [compactMass,Compact71_5_11_f7Table,hn]; omega
def Compact71_5_11_f7T1 := [some 0,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 2520,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
theorem Compact71_5_11_f7E1 : compactMass 71 [(2520,false)]=Compact71_5_11_f7Table Compact71_5_11_f7T1 := by
  rw [show compactMass 71 [(2520,false)]=compactStep 71 2520 false (compactMass 71 []) from rfl,Compact71_5_11_f7E0]
  funext r
  by_cases h : r<71
  · interval_cases r <;> decide +kernel
  · have hn : Compact71_5_11_f7T1[r]?=none := List.getElem?_eq_none (by simp [Compact71_5_11_f7T1]; omega)
    simp [compactStep,Compact71_5_11_f7Table,hn,h]
def Compact71_5_11_f7T2 := [some 0,none,none,some 2772,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 2520,none,none,some 5292,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
theorem Compact71_5_11_f7E2 : compactMass 71 [(2772,false), (2520,false)]=Compact71_5_11_f7Table Compact71_5_11_f7T2 := by
  rw [show compactMass 71 [(2772,false), (2520,false)]=compactStep 71 2772 false (compactMass 71 [(2520,false)]) from rfl,Compact71_5_11_f7E1]
  funext r
  by_cases h : r<71
  · interval_cases r <;> decide +kernel
  · have hn : Compact71_5_11_f7T2[r]?=none := List.getElem?_eq_none (by simp [Compact71_5_11_f7T2]; omega)
    simp [compactStep,Compact71_5_11_f7Table,hn,h]
def Compact71_5_11_f7T3 := [some 0,none,none,some 2772,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 3080,none,none,some 5852,none,none,none,none,some 2520,none,none,some 5292,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 5600,none,none,some 8372,none,none,none,none,none]
theorem Compact71_5_11_f7E3 : compactMass 71 [(3080,false), (2772,false), (2520,false)]=Compact71_5_11_f7Table Compact71_5_11_f7T3 := by
  rw [show compactMass 71 [(3080,false), (2772,false), (2520,false)]=compactStep 71 3080 false (compactMass 71 [(2772,false), (2520,false)]) from rfl,Compact71_5_11_f7E2]
  funext r
  by_cases h : r<71
  · interval_cases r <;> decide +kernel
  · have hn : Compact71_5_11_f7T3[r]?=none := List.getElem?_eq_none (by simp [Compact71_5_11_f7T3]; omega)
    simp [compactStep,Compact71_5_11_f7Table,hn,h]
def Compact71_5_11_f7T4 := [some 0,none,none,some 2772,none,none,none,none,none,none,none,none,none,some 6545,none,none,some 9317,none,none,none,none,some 5985,none,none,some 8757,none,none,some 3080,none,none,some 5852,none,none,none,none,some 2520,none,none,some 5292,none,none,none,none,none,none,none,none,none,some 9065,none,none,some 11837,none,none,none,none,none,some 3465,none,none,some 6237,none,some 5600,none,none,some 8372,none,none,none,none,none]
theorem Compact71_5_11_f7E4 : compactMass 71 [(3465,false), (3080,false), (2772,false), (2520,false)]=Compact71_5_11_f7Table Compact71_5_11_f7T4 := by
  rw [show compactMass 71 [(3465,false), (3080,false), (2772,false), (2520,false)]=compactStep 71 3465 false (compactMass 71 [(3080,false), (2772,false), (2520,false)]) from rfl,Compact71_5_11_f7E3]
  funext r
  by_cases h : r<71
  · interval_cases r <;> decide +kernel
  · have hn : Compact71_5_11_f7T4[r]?=none := List.getElem?_eq_none (by simp [Compact71_5_11_f7T4]; omega)
    simp [compactStep,Compact71_5_11_f7Table,hn,h]
def Compact71_5_11_f7T5 := [some 13277,none,none,none,none,some 9945,none,none,some 12717,none,none,some 7040,none,none,some 9812,none,none,none,none,some 6480,none,none,some 9252,none,none,none,none,none,none,none,none,none,some 13025,none,none,some 15797,none,none,none,none,none,some 7425,none,none,some 10197,none,some 9560,none,none,some 12332,none,none,none,none,none,some 3960,none,none,some 6732,none,none,none,none,none,none,none,none,none,some 10505,none,none]
theorem Compact71_5_11_f7E5 : compactMass 71 [(3960,true), (3465,false), (3080,false), (2772,false), (2520,false)]=Compact71_5_11_f7Table Compact71_5_11_f7T5 := by
  rw [show compactMass 71 [(3960,true), (3465,false), (3080,false), (2772,false), (2520,false)]=compactStep 71 3960 true (compactMass 71 [(3465,false), (3080,false), (2772,false), (2520,false)]) from rfl,Compact71_5_11_f7E4]
  funext r
  by_cases h : r<71
  · interval_cases r <;> decide +kernel
  · have hn : Compact71_5_11_f7T5[r]?=none := List.getElem?_eq_none (by simp [Compact71_5_11_f7T5]; omega)
    simp [compactStep,Compact71_5_11_f7Table,hn,h]
def Compact71_5_11_f7T6 := [some 13277,none,some 15125,none,none,some 17897,none,none,some 12717,none,some 14565,some 7040,none,some 17337,some 9812,none,some 11660,none,none,some 14432,none,none,some 9252,none,some 11100,none,none,some 13872,none,none,none,none,some 13025,none,none,some 15797,none,some 17645,none,none,some 20417,some 7425,none,none,some 10197,none,some 12045,none,none,some 14817,none,some 14180,none,none,some 16952,some 3960,none,none,some 6732,none,some 8580,none,none,some 11352,none,none,none,none,some 10505,none,none]
theorem Compact71_5_11_f7E6 : compactMass 71 [(4620,false), (3960,true), (3465,false), (3080,false), (2772,false), (2520,false)]=Compact71_5_11_f7Table Compact71_5_11_f7T6 := by
  rw [show compactMass 71 [(4620,false), (3960,true), (3465,false), (3080,false), (2772,false), (2520,false)]=compactStep 71 4620 false (compactMass 71 [(3960,true), (3465,false), (3080,false), (2772,false), (2520,false)]) from rfl,Compact71_5_11_f7E5]
  funext r
  by_cases h : r<71
  · interval_cases r <;> decide +kernel
  · have hn : Compact71_5_11_f7T6[r]?=none := List.getElem?_eq_none (by simp [Compact71_5_11_f7T6]; omega)
    simp [compactStep,Compact71_5_11_f7Table,hn,h]
def Compact71_5_11_f7T7 := [some 13277,none,some 15125,some 16049,none,some 17897,some 18821,none,some 20669,none,some 14565,some 23441,none,some 17337,some 18261,none,some 20109,some 12584,none,some 22881,some 15356,none,some 17204,none,some 11100,some 19976,none,some 13872,some 14796,none,some 16644,none,some 13025,some 19416,none,some 15797,none,some 17645,some 18569,none,some 20417,some 21341,none,some 23189,some 10197,none,some 25961,some 12969,none,some 14817,some 15741,some 14180,some 17589,none,some 16952,some 20361,none,some 19724,some 6732,none,some 22496,some 9504,none,some 11352,some 12276,none,some 14124,none,some 10505,some 16896,none]
theorem Compact71_5_11_f7E7 : compactMass 71 [(5544,false), (4620,false), (3960,true), (3465,false), (3080,false), (2772,false), (2520,false)]=Compact71_5_11_f7Table Compact71_5_11_f7T7 := by
  rw [show compactMass 71 [(5544,false), (4620,false), (3960,true), (3465,false), (3080,false), (2772,false), (2520,false)]=compactStep 71 5544 false (compactMass 71 [(4620,false), (3960,true), (3465,false), (3080,false), (2772,false), (2520,false)]) from rfl,Compact71_5_11_f7E6]
  funext r
  by_cases h : r<71
  · interval_cases r <;> decide +kernel
  · have hn : Compact71_5_11_f7T7[r]?=none := List.getElem?_eq_none (by simp [Compact71_5_11_f7T7]; omega)
    simp [compactStep,Compact71_5_11_f7Table,hn,h]
#print axioms Compact71_5_11_f7E7
end Erdos287
