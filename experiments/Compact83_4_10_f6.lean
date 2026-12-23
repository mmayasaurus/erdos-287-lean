module
public import ConditionalRowCompact
public import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def Compact83_4_10_f6Table (xs : List (Option Nat)) : CompactMass := fun r=>xs[r]?.getD none
def Compact83_4_10_f6T0 := [some 0,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
theorem Compact83_4_10_f6E0 : compactMass 83 []=Compact83_4_10_f6Table Compact83_4_10_f6T0 := by
  funext r
  by_cases h : r<83
  · interval_cases r <;> decide +kernel
  · have hn : Compact83_4_10_f6T0[r]?=none := List.getElem?_eq_none (by simp [Compact83_4_10_f6T0]; omega)
    simp [compactMass,Compact83_4_10_f6Table,hn]; omega
def Compact83_4_10_f6T1 := [some 0,none,none,some 252,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
theorem Compact83_4_10_f6E1 : compactMass 83 [(252,false)]=Compact83_4_10_f6Table Compact83_4_10_f6T1 := by
  rw [show compactMass 83 [(252,false)]=compactStep 83 252 false (compactMass 83 []) from rfl,Compact83_4_10_f6E0]
  funext r
  by_cases h : r<83
  · interval_cases r <;> decide +kernel
  · have hn : Compact83_4_10_f6T1[r]?=none := List.getElem?_eq_none (by simp [Compact83_4_10_f6T1]; omega)
    simp [compactStep,Compact83_4_10_f6Table,hn,h]
def Compact83_4_10_f6T2 := [some 0,none,none,some 252,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 280,none,none,some 532,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
theorem Compact83_4_10_f6E2 : compactMass 83 [(280,false), (252,false)]=Compact83_4_10_f6Table Compact83_4_10_f6T2 := by
  rw [show compactMass 83 [(280,false), (252,false)]=compactStep 83 280 false (compactMass 83 [(252,false)]) from rfl,Compact83_4_10_f6E1]
  funext r
  by_cases h : r<83
  · interval_cases r <;> decide +kernel
  · have hn : Compact83_4_10_f6T2[r]?=none := List.getElem?_eq_none (by simp [Compact83_4_10_f6T2]; omega)
    simp [compactStep,Compact83_4_10_f6Table,hn,h]
def Compact83_4_10_f6T3 := [some 0,none,none,some 252,none,none,none,none,none,none,none,none,none,none,some 595,none,none,some 847,none,none,none,none,none,none,none,none,none,none,none,none,none,some 280,none,none,some 532,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 315,none,none,some 567,none,none,none,none,none,none,none,none,none,none,none,none,none]
theorem Compact83_4_10_f6E3 : compactMass 83 [(315,false), (280,false), (252,false)]=Compact83_4_10_f6Table Compact83_4_10_f6T3 := by
  rw [show compactMass 83 [(315,false), (280,false), (252,false)]=compactStep 83 315 false (compactMass 83 [(280,false), (252,false)]) from rfl,Compact83_4_10_f6E2]
  funext r
  by_cases h : r<83
  · interval_cases r <;> decide +kernel
  · have hn : Compact83_4_10_f6T3[r]?=none := List.getElem?_eq_none (by simp [Compact83_4_10_f6T3]; omega)
    simp [compactStep,Compact83_4_10_f6Table,hn,h]
def Compact83_4_10_f6T4 := [some 0,none,none,some 252,none,none,none,none,none,none,none,some 675,none,none,some 927,none,none,some 847,none,none,none,none,none,none,none,none,none,none,some 360,none,none,some 612,none,none,some 532,none,none,none,none,none,none,none,some 955,none,none,some 1207,none,none,none,none,none,none,none,none,none,none,none,none,none,some 640,none,none,some 892,none,none,none,some 315,none,none,some 567,none,none,none,none,none,none,none,none,none,none,none,none,none]
theorem Compact83_4_10_f6E4 : compactMass 83 [(360,false), (315,false), (280,false), (252,false)]=Compact83_4_10_f6Table Compact83_4_10_f6T4 := by
  rw [show compactMass 83 [(360,false), (315,false), (280,false), (252,false)]=compactStep 83 360 false (compactMass 83 [(315,false), (280,false), (252,false)]) from rfl,Compact83_4_10_f6E3]
  funext r
  by_cases h : r<83
  · interval_cases r <;> decide +kernel
  · have hn : Compact83_4_10_f6T4[r]?=none := List.getElem?_eq_none (by simp [Compact83_4_10_f6T4]; omega)
    simp [compactStep,Compact83_4_10_f6Table,hn,h]
def Compact83_4_10_f6T5 := [none,none,none,none,none,some 420,none,none,some 672,none,none,none,none,none,none,none,some 1095,none,none,some 1347,none,none,some 1267,none,none,none,none,none,none,none,none,none,none,some 780,none,none,some 1032,none,none,some 952,none,none,none,none,none,none,none,some 1375,none,none,some 1627,none,none,none,none,none,none,none,none,none,none,none,none,none,some 1060,none,none,some 1312,none,none,none,some 735,none,none,some 987,none,none,none,none,none,none,none,none]
theorem Compact83_4_10_f6E5 : compactMass 83 [(420,true), (360,false), (315,false), (280,false), (252,false)]=Compact83_4_10_f6Table Compact83_4_10_f6T5 := by
  rw [show compactMass 83 [(420,true), (360,false), (315,false), (280,false), (252,false)]=compactStep 83 420 true (compactMass 83 [(360,false), (315,false), (280,false), (252,false)]) from rfl,Compact83_4_10_f6E4]
  funext r
  by_cases h : r<83
  · interval_cases r <;> decide +kernel
  · have hn : Compact83_4_10_f6T5[r]?=none := List.getElem?_eq_none (by simp [Compact83_4_10_f6T5]; omega)
    simp [compactStep,Compact83_4_10_f6Table,hn,h]
def Compact83_4_10_f6T6 := [none,none,none,none,none,some 420,none,none,some 672,none,none,some 924,none,none,some 1176,none,some 1095,none,none,some 1347,none,none,some 1599,none,none,some 1851,none,none,some 1771,none,none,none,none,some 780,none,none,some 1032,none,none,some 1284,none,none,some 1536,none,none,some 1456,none,some 1375,none,none,some 1627,none,none,some 1879,none,none,some 2131,none,none,none,none,none,none,none,some 1060,none,none,some 1312,none,none,some 1564,some 735,none,some 1816,some 987,none,none,some 1239,none,none,some 1491,none,none]
theorem Compact83_4_10_f6E6 : compactMass 83 [(504,false), (420,true), (360,false), (315,false), (280,false), (252,false)]=Compact83_4_10_f6Table Compact83_4_10_f6T6 := by
  rw [show compactMass 83 [(504,false), (420,true), (360,false), (315,false), (280,false), (252,false)]=compactStep 83 504 false (compactMass 83 [(420,true), (360,false), (315,false), (280,false), (252,false)]) from rfl,Compact83_4_10_f6E5]
  funext r
  by_cases h : r<83
  · interval_cases r <;> decide +kernel
  · have hn : Compact83_4_10_f6T6[r]?=none := List.getElem?_eq_none (by simp [Compact83_4_10_f6T6]; omega)
    simp [compactStep,Compact83_4_10_f6Table,hn,h]
def Compact83_4_10_f6T7 := [none,none,some 1662,none,none,some 1914,none,none,some 2166,none,none,some 2086,none,some 2005,some 1176,none,some 2257,none,none,some 2509,none,none,some 2761,none,none,some 1851,none,none,some 1771,none,some 1690,none,none,some 1942,none,none,some 2194,some 1365,none,some 2446,some 1617,none,some 1536,some 1869,none,some 1456,some 2121,some 1375,none,none,some 1627,none,none,some 1879,some 1050,none,some 2131,some 1302,none,none,some 1554,none,none,some 1806,some 1060,some 1725,none,some 1312,some 1977,none,some 1564,some 2229,none,some 1816,some 2481,none,none,some 2401,none,none,some 1491,none,some 1410]
theorem Compact83_4_10_f6E7 : compactMass 83 [(630,false), (504,false), (420,true), (360,false), (315,false), (280,false), (252,false)]=Compact83_4_10_f6Table Compact83_4_10_f6T7 := by
  rw [show compactMass 83 [(630,false), (504,false), (420,true), (360,false), (315,false), (280,false), (252,false)]=compactStep 83 630 false (compactMass 83 [(504,false), (420,true), (360,false), (315,false), (280,false), (252,false)]) from rfl,Compact83_4_10_f6E6]
  funext r
  by_cases h : r<83
  · interval_cases r <;> decide +kernel
  · have hn : Compact83_4_10_f6T7[r]?=none := List.getElem?_eq_none (by simp [Compact83_4_10_f6T7]; omega)
    simp [compactStep,Compact83_4_10_f6Table,hn,h]
#print axioms Compact83_4_10_f6E7
end Erdos287
