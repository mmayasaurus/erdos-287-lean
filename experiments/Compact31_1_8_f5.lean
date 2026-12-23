module
public import ConditionalRowCompact
public import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def Compact31_1_8_f5Table (xs : List (Option Nat)) : CompactMass := fun r=>xs[r]?.getD none
def Compact31_1_8_f5T0 := [some 0,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
theorem Compact31_1_8_f5E0 : compactMass 31 []=Compact31_1_8_f5Table Compact31_1_8_f5T0 := by
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f5T0[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f5T0]; omega)
    simp [compactMass,Compact31_1_8_f5Table,hn]; omega
def Compact31_1_8_f5T1 := [some 0,none,none,none,none,none,none,none,none,none,none,none,some 105,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
theorem Compact31_1_8_f5E1 : compactMass 31 [(105,false)]=Compact31_1_8_f5Table Compact31_1_8_f5T1 := by
  rw [show compactMass 31 [(105,false)]=compactStep 31 105 false (compactMass 31 []) from rfl,Compact31_1_8_f5E0]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f5T1[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f5T1]; omega)
    simp [compactStep,Compact31_1_8_f5Table,hn,h]
def Compact31_1_8_f5T2 := [some 0,none,none,none,none,none,none,none,some 225,none,none,none,some 105,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 120,none,none,none]
theorem Compact31_1_8_f5E2 : compactMass 31 [(120,false), (105,false)]=Compact31_1_8_f5Table Compact31_1_8_f5T2 := by
  rw [show compactMass 31 [(120,false), (105,false)]=compactStep 31 120 false (compactMass 31 [(105,false)]) from rfl,Compact31_1_8_f5E1]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f5T2[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f5T2]; omega)
    simp [compactStep,Compact31_1_8_f5Table,hn,h]
def Compact31_1_8_f5T3 := [some 0,none,none,none,none,none,none,none,some 225,none,none,none,some 260,none,none,none,some 140,none,none,none,none,none,none,none,some 365,none,none,some 120,some 245,none,none]
theorem Compact31_1_8_f5E3 : compactMass 31 [(140,false), (120,false), (105,false)]=Compact31_1_8_f5Table Compact31_1_8_f5T3 := by
  rw [show compactMass 31 [(140,false), (120,false), (105,false)]=compactStep 31 140 false (compactMass 31 [(120,false), (105,false)]) from rfl,Compact31_1_8_f5E2]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f5T3[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f5T3]; omega)
    simp [compactStep,Compact31_1_8_f5Table,hn,h]
def Compact31_1_8_f5T4 := [none,none,none,none,none,none,some 533,none,none,some 288,some 413,none,none,some 168,none,none,none,none,none,none,none,some 393,none,none,none,some 428,none,none,none,some 308,none]
theorem Compact31_1_8_f5E4 : compactMass 31 [(168,true), (140,false), (120,false), (105,false)]=Compact31_1_8_f5Table Compact31_1_8_f5T4 := by
  rw [show compactMass 31 [(168,true), (140,false), (120,false), (105,false)]=compactStep 31 168 true (compactMass 31 [(140,false), (120,false), (105,false)]) from rfl,Compact31_1_8_f5E3]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f5T4[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f5T4]; omega)
    simp [compactStep,Compact31_1_8_f5Table,hn,h]
def Compact31_1_8_f5T5 := [none,none,some 498,some 623,none,none,some 533,none,none,some 288,some 413,none,none,some 168,some 603,none,none,none,some 638,none,none,some 393,some 518,none,none,some 428,none,none,none,some 308,some 743]
theorem Compact31_1_8_f5E5 : compactMass 31 [(210,false), (168,true), (140,false), (120,false), (105,false)]=Compact31_1_8_f5Table Compact31_1_8_f5T5 := by
  rw [show compactMass 31 [(210,false), (168,true), (140,false), (120,false), (105,false)]=compactStep 31 210 false (compactMass 31 [(168,true), (140,false), (120,false), (105,false)]) from rfl,Compact31_1_8_f5E4]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f5T5[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f5T5]; omega)
    simp [compactStep,Compact31_1_8_f5Table,hn,h]
def Compact31_1_8_f5T6 := [some 1023,none,some 498,some 778,some 903,none,some 533,some 813,none,some 288,some 568,some 693,none,some 168,some 603,some 883,none,none,some 638,some 918,none,some 393,some 673,some 798,none,some 428,some 708,none,none,some 308,some 743]
theorem Compact31_1_8_f5E6 : compactMass 31 [(280,false), (210,false), (168,true), (140,false), (120,false), (105,false)]=Compact31_1_8_f5Table Compact31_1_8_f5T6 := by
  rw [show compactMass 31 [(280,false), (210,false), (168,true), (140,false), (120,false), (105,false)]=compactStep 31 280 false (compactMass 31 [(210,false), (168,true), (140,false), (120,false), (105,false)]) from rfl,Compact31_1_8_f5E5]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f5T6[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f5T6]; omega)
    simp [compactStep,Compact31_1_8_f5Table,hn,h]
def Compact31_1_8_f5T7 := [some 1023,some 1303,some 498,some 778,some 1058,some 1338,some 533,some 813,some 1093,some 1218,some 568,some 848,some 1128,some 168,some 603,some 883,some 1163,some 1443,some 638,some 918,some 1198,some 1323,some 673,some 953,some 1233,some 428,some 708,some 988,some 1113,some 308,some 743]
theorem Compact31_1_8_f5E7 : compactMass 31 [(420,false), (280,false), (210,false), (168,true), (140,false), (120,false), (105,false)]=Compact31_1_8_f5Table Compact31_1_8_f5T7 := by
  rw [show compactMass 31 [(420,false), (280,false), (210,false), (168,true), (140,false), (120,false), (105,false)]=compactStep 31 420 false (compactMass 31 [(280,false), (210,false), (168,true), (140,false), (120,false), (105,false)]) from rfl,Compact31_1_8_f5E6]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f5T7[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f5T7]; omega)
    simp [compactStep,Compact31_1_8_f5Table,hn,h]
def Compact31_1_8_f5T8 := [some 1953,some 1303,some 1583,some 1863,some 2143,some 1338,some 1618,some 1898,some 2178,some 1373,some 1653,some 1933,some 2058,some 1408,some 1688,some 1968,some 1163,some 1443,some 1723,some 2003,some 2283,some 1478,some 1758,some 2038,some 2163,some 1513,some 1793,some 2073,some 1268,some 1548,some 1828]
theorem Compact31_1_8_f5E8 : compactMass 31 [(840,false), (420,false), (280,false), (210,false), (168,true), (140,false), (120,false), (105,false)]=Compact31_1_8_f5Table Compact31_1_8_f5T8 := by
  rw [show compactMass 31 [(840,false), (420,false), (280,false), (210,false), (168,true), (140,false), (120,false), (105,false)]=compactStep 31 840 false (compactMass 31 [(420,false), (280,false), (210,false), (168,true), (140,false), (120,false), (105,false)]) from rfl,Compact31_1_8_f5E7]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f5T8[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f5T8]; omega)
    simp [compactStep,Compact31_1_8_f5Table,hn,h]
#print axioms Compact31_1_8_f5E8
end Erdos287
