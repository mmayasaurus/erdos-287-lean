module
public import ConditionalRowCompact
public import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def Compact31_1_8_f4Table (xs : List (Option Nat)) : CompactMass := fun r=>xs[r]?.getD none
def Compact31_1_8_f4T0 := [some 0,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
theorem Compact31_1_8_f4E0 : compactMass 31 []=Compact31_1_8_f4Table Compact31_1_8_f4T0 := by
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f4T0[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f4T0]; omega)
    simp [compactMass,Compact31_1_8_f4Table,hn]; omega
def Compact31_1_8_f4T1 := [some 0,none,none,none,none,none,none,none,none,none,none,none,some 105,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
theorem Compact31_1_8_f4E1 : compactMass 31 [(105,false)]=Compact31_1_8_f4Table Compact31_1_8_f4T1 := by
  rw [show compactMass 31 [(105,false)]=compactStep 31 105 false (compactMass 31 []) from rfl,Compact31_1_8_f4E0]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f4T1[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f4T1]; omega)
    simp [compactStep,Compact31_1_8_f4Table,hn,h]
def Compact31_1_8_f4T2 := [some 0,none,none,none,none,none,none,none,some 225,none,none,none,some 105,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 120,none,none,none]
theorem Compact31_1_8_f4E2 : compactMass 31 [(120,false), (105,false)]=Compact31_1_8_f4Table Compact31_1_8_f4T2 := by
  rw [show compactMass 31 [(120,false), (105,false)]=compactStep 31 120 false (compactMass 31 [(105,false)]) from rfl,Compact31_1_8_f4E1]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f4T2[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f4T2]; omega)
    simp [compactStep,Compact31_1_8_f4Table,hn,h]
def Compact31_1_8_f4T3 := [some 0,none,none,none,none,none,none,none,some 225,none,none,none,some 260,none,none,none,some 140,none,none,none,none,none,none,none,some 365,none,none,some 120,some 245,none,none]
theorem Compact31_1_8_f4E3 : compactMass 31 [(140,false), (120,false), (105,false)]=Compact31_1_8_f4Table Compact31_1_8_f4T3 := by
  rw [show compactMass 31 [(140,false), (120,false), (105,false)]=compactStep 31 140 false (compactMass 31 [(120,false), (105,false)]) from rfl,Compact31_1_8_f4E2]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f4T3[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f4T3]; omega)
    simp [compactStep,Compact31_1_8_f4Table,hn,h]
def Compact31_1_8_f4T4 := [some 0,none,none,none,none,none,some 533,none,some 225,some 288,some 413,none,some 260,some 168,none,none,some 140,none,none,none,none,some 393,none,none,some 365,some 428,none,some 120,some 245,some 308,none]
theorem Compact31_1_8_f4E4 : compactMass 31 [(168,false), (140,false), (120,false), (105,false)]=Compact31_1_8_f4Table Compact31_1_8_f4T4 := by
  rw [show compactMass 31 [(168,false), (140,false), (120,false), (105,false)]=compactStep 31 168 false (compactMass 31 [(140,false), (120,false), (105,false)]) from rfl,Compact31_1_8_f4E3]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f4T4[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f4T4]; omega)
    simp [compactStep,Compact31_1_8_f4Table,hn,h]
def Compact31_1_8_f4T5 := [none,some 435,some 498,some 623,none,some 470,some 378,none,none,some 350,none,none,none,none,some 603,none,none,some 575,some 638,none,some 330,some 455,some 518,none,some 210,none,none,none,none,none,some 743]
theorem Compact31_1_8_f4E5 : compactMass 31 [(210,true), (168,false), (140,false), (120,false), (105,false)]=Compact31_1_8_f4Table Compact31_1_8_f4T5 := by
  rw [show compactMass 31 [(210,true), (168,false), (140,false), (120,false), (105,false)]=compactStep 31 210 true (compactMass 31 [(168,false), (140,false), (120,false), (105,false)]) from rfl,Compact31_1_8_f4E4]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f4T5[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f4T5]; omega)
    simp [compactStep,Compact31_1_8_f4Table,hn,h]
def Compact31_1_8_f4T6 := [some 1023,some 435,some 715,some 778,some 903,some 470,some 750,some 658,none,some 350,some 630,none,none,none,some 603,some 883,none,some 575,some 855,some 918,some 330,some 610,some 735,some 798,some 210,some 490,none,none,none,none,some 743]
theorem Compact31_1_8_f4E6 : compactMass 31 [(280,false), (210,true), (168,false), (140,false), (120,false), (105,false)]=Compact31_1_8_f4Table Compact31_1_8_f4T6 := by
  rw [show compactMass 31 [(280,false), (210,true), (168,false), (140,false), (120,false), (105,false)]=compactStep 31 280 false (compactMass 31 [(210,true), (168,false), (140,false), (120,false), (105,false)]) from rfl,Compact31_1_8_f4E5]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f4T6[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f4T6]; omega)
    simp [compactStep,Compact31_1_8_f4Table,hn,h]
def Compact31_1_8_f4T7 := [some 1023,some 1303,some 715,some 995,some 1275,some 1338,some 750,some 1030,some 1155,some 1218,some 630,some 910,none,none,some 603,some 883,some 1163,some 1443,some 855,some 1135,some 1198,some 1323,some 890,some 1170,some 1078,some 490,some 770,some 1050,none,none,some 743]
theorem Compact31_1_8_f4E7 : compactMass 31 [(420,false), (280,false), (210,true), (168,false), (140,false), (120,false), (105,false)]=Compact31_1_8_f4Table Compact31_1_8_f4T7 := by
  rw [show compactMass 31 [(420,false), (280,false), (210,true), (168,false), (140,false), (120,false), (105,false)]=compactStep 31 420 false (compactMass 31 [(280,false), (210,true), (168,false), (140,false), (120,false), (105,false)]) from rfl,Compact31_1_8_f4E6]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f4T7[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f4T7]; omega)
    simp [compactStep,Compact31_1_8_f4Table,hn,h]
def Compact31_1_8_f4T8 := [some 1023,some 1303,some 1583,some 1863,some 2143,some 1555,some 1835,some 2115,some 2178,some 1590,some 1870,some 1995,some 2058,some 1470,some 1750,some 883,some 1163,some 1443,some 1723,some 2003,some 2283,some 1695,some 1975,some 2038,some 2163,some 1730,some 2010,some 1918,some 1330,some 1610,some 1890]
theorem Compact31_1_8_f4E8 : compactMass 31 [(840,false), (420,false), (280,false), (210,true), (168,false), (140,false), (120,false), (105,false)]=Compact31_1_8_f4Table Compact31_1_8_f4T8 := by
  rw [show compactMass 31 [(840,false), (420,false), (280,false), (210,true), (168,false), (140,false), (120,false), (105,false)]=compactStep 31 840 false (compactMass 31 [(420,false), (280,false), (210,true), (168,false), (140,false), (120,false), (105,false)]) from rfl,Compact31_1_8_f4E7]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_1_8_f4T8[r]?=none := List.getElem?_eq_none (by simp [Compact31_1_8_f4T8]; omega)
    simp [compactStep,Compact31_1_8_f4Table,hn,h]
#print axioms Compact31_1_8_f4E8
end Erdos287
