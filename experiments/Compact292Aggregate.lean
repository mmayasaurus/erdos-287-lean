module
public import CompactSublistBridge
public import CompactForcedExamples
public import JointMass92Actual
public import Compact31_10_27
public import Compact37_8_22
public import Compact41_8_20
public import Compact43_7_19
public import Compact47_7_17
public import Compact53_6_15
public import Compact59_5_14
public import Compact61_5_13
public import Compact67_5_12
public import Compact71_5_11
public import Compact73_4_11
public import Compact83_4_10
public import Compact89_4_9
public import Compact101_3_8
public import Compact107_3_7
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem compact_unforced_bound (p : Nat) (hp : 0<p) (xs cs : List Nat) (w : Nat→Nat) (h : xs.Sublist cs) (U : Nat)
    (hmod : (xs.map w).sum%p=0) (ht : compactMass p ((cs.map w).map (fun v=>(v,false))) 0=some U) : (xs.map w).sum≤U := by
  obtain ⟨u,hu,hle⟩ := compactMass_sound p hp _ _ (sublist_conditional_empty _ _ (h.map w))
  simp only [hmod] at hu
  rw [ht] at hu
  simp at hu
  omega
theorem row292_31 (ks : List Nat) (h : ks.Sublist [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) (hm : (ks.map (fun c=>80313433200/c)).sum%31=0) : (ks.map (fun c=>80313433200/c)).sum≤81316427453 := by
  apply compact_unforced_bound 31 (by decide) ks [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (fun c=>80313433200/c) h 81316427453 hm
  change compactMass 31 [(8031343320,false), (7301221200,false), (6692786100,false), (6177956400,false), (5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)] 0=some 81316427453
  rw [Compact31_10_27E18]
  decide +kernel
theorem row292_37 (ks : List Nat) (h : ks.Sublist [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (hm : (ks.map (fun c=>232792560/c)).sum%37=0) : (ks.map (fun c=>232792560/c)).sum≤226496943 := by
  apply compact_unforced_bound 37 (by decide) ks [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (fun c=>232792560/c) h 226496943 hm
  change compactMass 37 [(29099070,false), (25865840,false), (23279256,false), (21162960,false), (19399380,false), (17907120,false), (16628040,false), (15519504,false), (14549535,false), (13693680,false), (12932920,false), (12252240,false), (11639628,false), (11085360,false), (10581480,false)] 0=some 226496943
  rw [Compact37_8_22E15]
  decide +kernel
theorem row292_41 (ks : List Nat) (h : ks.Sublist [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]) (hm : (ks.map (fun c=>232792560/c)).sum%41=0) : (ks.map (fun c=>232792560/c)).sum≤190688745 := by
  apply compact_unforced_bound 41 (by decide) ks [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (fun c=>232792560/c) h 190688745 hm
  change compactMass 41 [(29099070,false), (25865840,false), (23279256,false), (21162960,false), (19399380,false), (17907120,false), (16628040,false), (15519504,false), (14549535,false), (13693680,false), (12932920,false), (12252240,false), (11639628,false)] 0=some 190688745
  rw [Compact41_8_20E13]
  decide +kernel
theorem row292_43 (ks : List Nat) (h : ks.Sublist [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]) (hm : (ks.map (fun c=>232792560/c)).sum%43=0) : (ks.map (fun c=>232792560/c)).sum≤227773881 := by
  apply compact_unforced_bound 43 (by decide) ks [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (fun c=>232792560/c) h 227773881 hm
  change compactMass 43 [(33256080,false), (29099070,false), (25865840,false), (23279256,false), (21162960,false), (19399380,false), (17907120,false), (16628040,false), (15519504,false), (14549535,false), (13693680,false), (12932920,false), (12252240,false)] 0=some 227773881
  rw [Compact43_7_19E13]
  decide +kernel
theorem row292_47 (ks : List Nat) (h : ks.Sublist [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]) (hm : (ks.map (fun c=>12252240/c)).sum%47=0) : (ks.map (fun c=>12252240/c)).sum≤9276390 := by
  apply compact_unforced_bound 47 (by decide) ks [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (fun c=>12252240/c) h 9276390 hm
  change compactMass 47 [(1750320,false), (1531530,false), (1361360,false), (1225224,false), (1113840,false), (1021020,false), (942480,false), (875160,false), (816816,false), (765765,false), (720720,false)] 0=some 9276390
  rw [Compact47_7_17E11]
  decide +kernel
theorem row292_53 (ks : List Nat) (h : ks.Sublist [6, 7, 8, 9, 10, 11, 12, 13, 14, 15]) (hm : (ks.map (fun c=>360360/c)).sum%53=0) : (ks.map (fun c=>360360/c)).sum≤297860 := by
  apply compact_unforced_bound 53 (by decide) ks [6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun c=>360360/c) h 297860 hm
  change compactMass 53 [(60060,false), (51480,false), (45045,false), (40040,false), (36036,false), (32760,false), (30030,false), (27720,false), (25740,false), (24024,false)] 0=some 297860
  rw [Compact53_6_15E10]
  decide +kernel
theorem row292_59 (ks : List Nat) (h : ks.Sublist [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]) (hm : (ks.map (fun c=>360360/c)).sum%59=0) : (ks.map (fun c=>360360/c)).sum≤348218 := by
  apply compact_unforced_bound 59 (by decide) ks [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun c=>360360/c) h 348218 hm
  change compactMass 59 [(72072,false), (60060,false), (51480,false), (45045,false), (40040,false), (36036,false), (32760,false), (30030,false), (27720,false), (25740,false)] 0=some 348218
  rw [Compact59_5_14E10]
  decide +kernel
theorem row292_61 (ks : List Nat) (h : ks.Sublist [5, 6, 7, 8, 9, 10, 11, 12, 13]) (hm : (ks.map (fun c=>360360/c)).sum%61=0) : (ks.map (fun c=>360360/c)).sum≤355203 := by
  apply compact_unforced_bound 61 (by decide) ks [5, 6, 7, 8, 9, 10, 11, 12, 13] (fun c=>360360/c) h 355203 hm
  change compactMass 61 [(72072,false), (60060,false), (51480,false), (45045,false), (40040,false), (36036,false), (32760,false), (30030,false), (27720,false)] 0=some 355203
  rw [Compact61_5_13E9]
  decide +kernel
theorem row292_67 (ks : List Nat) (h : ks.Sublist [5, 6, 7, 8, 9, 10, 11, 12]) (hm : (ks.map (fun c=>27720/c)).sum%67=0) : (ks.map (fun c=>27720/c)).sum≤23651 := by
  apply compact_unforced_bound 67 (by decide) ks [5, 6, 7, 8, 9, 10, 11, 12] (fun c=>27720/c) h 23651 hm
  change compactMass 67 [(5544,false), (4620,false), (3960,false), (3465,false), (3080,false), (2772,false), (2520,false), (2310,false)] 0=some 23651
  rw [Compact67_5_12E8]
  decide +kernel
theorem row292_71 (ks : List Nat) (h : ks.Sublist [5, 6, 7, 8, 9, 10, 11]) (hm : (ks.map (fun c=>27720/c)).sum%71=0) : (ks.map (fun c=>27720/c)).sum≤16401 := by
  apply compact_unforced_bound 71 (by decide) ks [5, 6, 7, 8, 9, 10, 11] (fun c=>27720/c) h 16401 hm
  change compactMass 71 [(5544,false), (4620,false), (3960,false), (3465,false), (3080,false), (2772,false), (2520,false)] 0=some 16401
  rw [Compact71_5_11E7]
  decide +kernel
theorem row292_73 (ks : List Nat) (h : ks.Sublist [4, 5, 6, 7, 8, 9, 10, 11]) (hm : (ks.map (fun c=>27720/c)).sum%73=0) : (ks.map (fun c=>27720/c)).sum≤16644 := by
  apply compact_unforced_bound 73 (by decide) ks [4, 5, 6, 7, 8, 9, 10, 11] (fun c=>27720/c) h 16644 hm
  change compactMass 73 [(6930,false), (5544,false), (4620,false), (3960,false), (3465,false), (3080,false), (2772,false), (2520,false)] 0=some 16644
  rw [Compact73_4_11E8]
  decide +kernel
theorem row292_83 (ks : List Nat) (h : ks.Sublist [4, 5, 6, 7, 8, 9, 10]) (hm : (ks.map (fun c=>2520/c)).sum%83=0) : (ks.map (fun c=>2520/c)).sum≤1494 := by
  apply compact_unforced_bound 83 (by decide) ks [4, 5, 6, 7, 8, 9, 10] (fun c=>2520/c) h 1494 hm
  change compactMass 83 [(630,false), (504,false), (420,false), (360,false), (315,false), (280,false), (252,false)] 0=some 1494
  rw [Compact83_4_10E7]
  decide +kernel
theorem row292_89 (ks : List Nat) (h : ks.Sublist [4, 5, 6, 7, 8, 9]) (hm : (ks.map (fun c=>2520/c)).sum%89=0) : (ks.map (fun c=>2520/c)).sum≤1869 := by
  apply compact_unforced_bound 89 (by decide) ks [4, 5, 6, 7, 8, 9] (fun c=>2520/c) h 1869 hm
  change compactMass 89 [(630,false), (504,false), (420,false), (360,false), (315,false), (280,false)] 0=some 1869
  rw [Compact89_4_9E6]
  decide +kernel
theorem row292_101 (ks : List Nat) (h : ks.Sublist [3, 4, 5, 6, 7, 8]) (hm : (ks.map (fun c=>840/c)).sum%101=0) : (ks.map (fun c=>840/c)).sum≤505 := by
  apply compact_unforced_bound 101 (by decide) ks [3, 4, 5, 6, 7, 8] (fun c=>840/c) h 505 hm
  change compactMass 101 [(280,false), (210,false), (168,false), (140,false), (120,false), (105,false)] 0=some 505
  rw [Compact101_3_8E6]
  decide +kernel
theorem row292_107 (ks : List Nat) (h : ks.Sublist [3, 4, 5, 6, 7]) (hm : (ks.map (fun c=>420/c)).sum%107=0) : (ks.map (fun c=>420/c)).sum≤214 := by
  apply compact_unforced_bound 107 (by decide) ks [3, 4, 5, 6, 7] (fun c=>420/c) h 214 hm
  change compactMass 107 [(140,false), (105,false), (84,false), (70,false), (60,false)] 0=some 214
  rw [Compact107_3_7E5]
  decide +kernel
#print axioms compact_unforced_bound
#print axioms row292_31
end Erdos287

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem compact292_actual (xs : List Nat) (hs : xs.Sublist (List.range' 292 552))
    (hpos : ∀ d∈xs,0<d) (hg : 497∈xs ∨ 498∈xs) : numer xs≠denom xs := by
  intro he
  have rowMem (q c : Nat) (hq : 0<q) : c∈((xs.filter (fun d=>decide (q∣d))).map (fun d=>d/q)) ↔ q*c∈xs := by
    constructor
    · intro hm
      obtain ⟨d,hd,heq⟩ := List.mem_map.mp hm
      obtain ⟨hm,hdiv⟩ := List.mem_filter.mp hd
      have hh : q∣d := of_decide_eq_true hdiv
      have hprod := Nat.div_mul_cancel hh
      rw [heq,Nat.mul_comm] at hprod
      exact hprod ▸ hm
    · intro hm
      refine List.mem_map.mpr ⟨q*c, List.mem_filter.mpr ⟨hm,decide_eq_true (dvd_mul_right q c)⟩,?_⟩
      exact Nat.mul_div_cancel_left c hq
  let ks31 := (xs.filter (fun d=>decide (31∣d))).map (fun d=>d/31)
  have sub31 : ks31.Sublist [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by
    have hh := (hs.filter (fun d=>decide (31∣d))).map (fun d=>d/31)
    rw [show ((List.range' 292 552).filter (fun d=>decide (31∣d))).map (fun d=>d/31)=[10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] by decide +kernel] at hh
    exact hh
  have p31 : ∀ r : Nat,r∣31 → 1<r → r<31 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 31 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh31 := top_layer_congruence 31 0 80313433200 xs (by decide) p31 hpos he (by
    intro d hm hd
    have hh : d/31∈ks31 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],c∣80313433200 by decide +kernel) _ (sub31.subset hh))
  have hm31 : (ks31.map (fun c=>80313433200/c)).sum%31=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks31, Function.comp_def] using hh31)
  have hb31 := row292_31 ks31 sub31 hm31
  let ks37 := (xs.filter (fun d=>decide (37∣d))).map (fun d=>d/37)
  have sub37 : ks37.Sublist [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] := by
    have hh := (hs.filter (fun d=>decide (37∣d))).map (fun d=>d/37)
    rw [show ((List.range' 292 552).filter (fun d=>decide (37∣d))).map (fun d=>d/37)=[8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] by decide +kernel] at hh
    exact hh
  have p37 : ∀ r : Nat,r∣37 → 1<r → r<37 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 37 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh37 := top_layer_congruence 37 0 232792560 xs (by decide) p37 hpos he (by
    intro d hm hd
    have hh : d/37∈ks37 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22],c∣232792560 by decide +kernel) _ (sub37.subset hh))
  have hm37 : (ks37.map (fun c=>232792560/c)).sum%37=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks37, Function.comp_def] using hh37)
  have hb37 := row292_37 ks37 sub37 hm37
  let ks41 := (xs.filter (fun d=>decide (41∣d))).map (fun d=>d/41)
  have sub41 : ks41.Sublist [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] := by
    have hh := (hs.filter (fun d=>decide (41∣d))).map (fun d=>d/41)
    rw [show ((List.range' 292 552).filter (fun d=>decide (41∣d))).map (fun d=>d/41)=[8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] by decide +kernel] at hh
    exact hh
  have p41 : ∀ r : Nat,r∣41 → 1<r → r<41 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 41 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh41 := top_layer_congruence 41 0 232792560 xs (by decide) p41 hpos he (by
    intro d hm hd
    have hh : d/41∈ks41 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20],c∣232792560 by decide +kernel) _ (sub41.subset hh))
  have hm41 : (ks41.map (fun c=>232792560/c)).sum%41=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks41, Function.comp_def] using hh41)
  have hb41 := row292_41 ks41 sub41 hm41
  let ks43 := (xs.filter (fun d=>decide (43∣d))).map (fun d=>d/43)
  have sub43 : ks43.Sublist [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by
    have hh := (hs.filter (fun d=>decide (43∣d))).map (fun d=>d/43)
    rw [show ((List.range' 292 552).filter (fun d=>decide (43∣d))).map (fun d=>d/43)=[7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] by decide +kernel] at hh
    exact hh
  have p43 : ∀ r : Nat,r∣43 → 1<r → r<43 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 43 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh43 := top_layer_congruence 43 0 232792560 xs (by decide) p43 hpos he (by
    intro d hm hd
    have hh : d/43∈ks43 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19],c∣232792560 by decide +kernel) _ (sub43.subset hh))
  have hm43 : (ks43.map (fun c=>232792560/c)).sum%43=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks43, Function.comp_def] using hh43)
  have hb43 := row292_43 ks43 sub43 hm43
  let ks47 := (xs.filter (fun d=>decide (47∣d))).map (fun d=>d/47)
  have sub47 : ks47.Sublist [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] := by
    have hh := (hs.filter (fun d=>decide (47∣d))).map (fun d=>d/47)
    rw [show ((List.range' 292 552).filter (fun d=>decide (47∣d))).map (fun d=>d/47)=[7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] by decide +kernel] at hh
    exact hh
  have p47 : ∀ r : Nat,r∣47 → 1<r → r<47 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 47 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh47 := top_layer_congruence 47 0 12252240 xs (by decide) p47 hpos he (by
    intro d hm hd
    have hh : d/47∈ks47 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],c∣12252240 by decide +kernel) _ (sub47.subset hh))
  have hm47 : (ks47.map (fun c=>12252240/c)).sum%47=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks47, Function.comp_def] using hh47)
  have hb47 := row292_47 ks47 sub47 hm47
  let ks53 := (xs.filter (fun d=>decide (53∣d))).map (fun d=>d/53)
  have sub53 : ks53.Sublist [6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
    have hh := (hs.filter (fun d=>decide (53∣d))).map (fun d=>d/53)
    rw [show ((List.range' 292 552).filter (fun d=>decide (53∣d))).map (fun d=>d/53)=[6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide +kernel] at hh
    exact hh
  have p53 : ∀ r : Nat,r∣53 → 1<r → r<53 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 53 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh53 := top_layer_congruence 53 0 360360 xs (by decide) p53 hpos he (by
    intro d hm hd
    have hh : d/53∈ks53 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[6, 7, 8, 9, 10, 11, 12, 13, 14, 15],c∣360360 by decide +kernel) _ (sub53.subset hh))
  have hm53 : (ks53.map (fun c=>360360/c)).sum%53=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks53, Function.comp_def] using hh53)
  have hb53 := row292_53 ks53 sub53 hm53
  let ks59 := (xs.filter (fun d=>decide (59∣d))).map (fun d=>d/59)
  have sub59 : ks59.Sublist [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by
    have hh := (hs.filter (fun d=>decide (59∣d))).map (fun d=>d/59)
    rw [show ((List.range' 292 552).filter (fun d=>decide (59∣d))).map (fun d=>d/59)=[5, 6, 7, 8, 9, 10, 11, 12, 13, 14] by decide +kernel] at hh
    exact hh
  have p59 : ∀ r : Nat,r∣59 → 1<r → r<59 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 59 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh59 := top_layer_congruence 59 0 360360 xs (by decide) p59 hpos he (by
    intro d hm hd
    have hh : d/59∈ks59 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[5, 6, 7, 8, 9, 10, 11, 12, 13, 14],c∣360360 by decide +kernel) _ (sub59.subset hh))
  have hm59 : (ks59.map (fun c=>360360/c)).sum%59=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks59, Function.comp_def] using hh59)
  have hb59 := row292_59 ks59 sub59 hm59
  let ks61 := (xs.filter (fun d=>decide (61∣d))).map (fun d=>d/61)
  have sub61 : ks61.Sublist [5, 6, 7, 8, 9, 10, 11, 12, 13] := by
    have hh := (hs.filter (fun d=>decide (61∣d))).map (fun d=>d/61)
    rw [show ((List.range' 292 552).filter (fun d=>decide (61∣d))).map (fun d=>d/61)=[5, 6, 7, 8, 9, 10, 11, 12, 13] by decide +kernel] at hh
    exact hh
  have p61 : ∀ r : Nat,r∣61 → 1<r → r<61 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 61 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh61 := top_layer_congruence 61 0 360360 xs (by decide) p61 hpos he (by
    intro d hm hd
    have hh : d/61∈ks61 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[5, 6, 7, 8, 9, 10, 11, 12, 13],c∣360360 by decide +kernel) _ (sub61.subset hh))
  have hm61 : (ks61.map (fun c=>360360/c)).sum%61=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks61, Function.comp_def] using hh61)
  have hb61 := row292_61 ks61 sub61 hm61
  let ks67 := (xs.filter (fun d=>decide (67∣d))).map (fun d=>d/67)
  have sub67 : ks67.Sublist [5, 6, 7, 8, 9, 10, 11, 12] := by
    have hh := (hs.filter (fun d=>decide (67∣d))).map (fun d=>d/67)
    rw [show ((List.range' 292 552).filter (fun d=>decide (67∣d))).map (fun d=>d/67)=[5, 6, 7, 8, 9, 10, 11, 12] by decide +kernel] at hh
    exact hh
  have p67 : ∀ r : Nat,r∣67 → 1<r → r<67 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 67 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh67 := top_layer_congruence 67 0 27720 xs (by decide) p67 hpos he (by
    intro d hm hd
    have hh : d/67∈ks67 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[5, 6, 7, 8, 9, 10, 11, 12],c∣27720 by decide +kernel) _ (sub67.subset hh))
  have hm67 : (ks67.map (fun c=>27720/c)).sum%67=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks67, Function.comp_def] using hh67)
  have hb67 := row292_67 ks67 sub67 hm67
  let ks71 := (xs.filter (fun d=>decide (71∣d))).map (fun d=>d/71)
  have sub71 : ks71.Sublist [5, 6, 7, 8, 9, 10, 11] := by
    have hh := (hs.filter (fun d=>decide (71∣d))).map (fun d=>d/71)
    rw [show ((List.range' 292 552).filter (fun d=>decide (71∣d))).map (fun d=>d/71)=[5, 6, 7, 8, 9, 10, 11] by decide +kernel] at hh
    exact hh
  have p71 : ∀ r : Nat,r∣71 → 1<r → r<71 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 71 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh71 := top_layer_congruence 71 0 27720 xs (by decide) p71 hpos he (by
    intro d hm hd
    have hh : d/71∈ks71 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[5, 6, 7, 8, 9, 10, 11],c∣27720 by decide +kernel) _ (sub71.subset hh))
  have hm71 : (ks71.map (fun c=>27720/c)).sum%71=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks71, Function.comp_def] using hh71)
  have hb71 := row292_71 ks71 sub71 hm71
  let ks73 := (xs.filter (fun d=>decide (73∣d))).map (fun d=>d/73)
  have sub73 : ks73.Sublist [4, 5, 6, 7, 8, 9, 10, 11] := by
    have hh := (hs.filter (fun d=>decide (73∣d))).map (fun d=>d/73)
    rw [show ((List.range' 292 552).filter (fun d=>decide (73∣d))).map (fun d=>d/73)=[4, 5, 6, 7, 8, 9, 10, 11] by decide +kernel] at hh
    exact hh
  have p73 : ∀ r : Nat,r∣73 → 1<r → r<73 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 73 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh73 := top_layer_congruence 73 0 27720 xs (by decide) p73 hpos he (by
    intro d hm hd
    have hh : d/73∈ks73 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[4, 5, 6, 7, 8, 9, 10, 11],c∣27720 by decide +kernel) _ (sub73.subset hh))
  have hm73 : (ks73.map (fun c=>27720/c)).sum%73=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks73, Function.comp_def] using hh73)
  have hb73 := row292_73 ks73 sub73 hm73
  let ks83 := (xs.filter (fun d=>decide (83∣d))).map (fun d=>d/83)
  have sub83 : ks83.Sublist [4, 5, 6, 7, 8, 9, 10] := by
    have hh := (hs.filter (fun d=>decide (83∣d))).map (fun d=>d/83)
    rw [show ((List.range' 292 552).filter (fun d=>decide (83∣d))).map (fun d=>d/83)=[4, 5, 6, 7, 8, 9, 10] by decide +kernel] at hh
    exact hh
  have p83 : ∀ r : Nat,r∣83 → 1<r → r<83 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 83 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh83 := top_layer_congruence 83 0 2520 xs (by decide) p83 hpos he (by
    intro d hm hd
    have hh : d/83∈ks83 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[4, 5, 6, 7, 8, 9, 10],c∣2520 by decide +kernel) _ (sub83.subset hh))
  have hm83 : (ks83.map (fun c=>2520/c)).sum%83=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks83, Function.comp_def] using hh83)
  have hb83 := row292_83 ks83 sub83 hm83
  let ks89 := (xs.filter (fun d=>decide (89∣d))).map (fun d=>d/89)
  have sub89 : ks89.Sublist [4, 5, 6, 7, 8, 9] := by
    have hh := (hs.filter (fun d=>decide (89∣d))).map (fun d=>d/89)
    rw [show ((List.range' 292 552).filter (fun d=>decide (89∣d))).map (fun d=>d/89)=[4, 5, 6, 7, 8, 9] by decide +kernel] at hh
    exact hh
  have p89 : ∀ r : Nat,r∣89 → 1<r → r<89 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 89 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh89 := top_layer_congruence 89 0 2520 xs (by decide) p89 hpos he (by
    intro d hm hd
    have hh : d/89∈ks89 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[4, 5, 6, 7, 8, 9],c∣2520 by decide +kernel) _ (sub89.subset hh))
  have hm89 : (ks89.map (fun c=>2520/c)).sum%89=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks89, Function.comp_def] using hh89)
  have hb89 := row292_89 ks89 sub89 hm89
  let ks101 := (xs.filter (fun d=>decide (101∣d))).map (fun d=>d/101)
  have sub101 : ks101.Sublist [3, 4, 5, 6, 7, 8] := by
    have hh := (hs.filter (fun d=>decide (101∣d))).map (fun d=>d/101)
    rw [show ((List.range' 292 552).filter (fun d=>decide (101∣d))).map (fun d=>d/101)=[3, 4, 5, 6, 7, 8] by decide +kernel] at hh
    exact hh
  have p101 : ∀ r : Nat,r∣101 → 1<r → r<101 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 101 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh101 := top_layer_congruence 101 0 840 xs (by decide) p101 hpos he (by
    intro d hm hd
    have hh : d/101∈ks101 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[3, 4, 5, 6, 7, 8],c∣840 by decide +kernel) _ (sub101.subset hh))
  have hm101 : (ks101.map (fun c=>840/c)).sum%101=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks101, Function.comp_def] using hh101)
  have hb101 := row292_101 ks101 sub101 hm101
  let ks107 := (xs.filter (fun d=>decide (107∣d))).map (fun d=>d/107)
  have sub107 : ks107.Sublist [3, 4, 5, 6, 7] := by
    have hh := (hs.filter (fun d=>decide (107∣d))).map (fun d=>d/107)
    rw [show ((List.range' 292 552).filter (fun d=>decide (107∣d))).map (fun d=>d/107)=[3, 4, 5, 6, 7] by decide +kernel] at hh
    exact hh
  have p107 : ∀ r : Nat,r∣107 → 1<r → r<107 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 107 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh107 := top_layer_congruence 107 0 420 xs (by decide) p107 hpos he (by
    intro d hm hd
    have hh : d/107∈ks107 := by apply List.mem_map.mpr; exact ⟨d,List.mem_filter.mpr ⟨hm,by simpa using hd⟩,rfl⟩
    exact (show ∀ c∈[3, 4, 5, 6, 7],c∣420 by decide +kernel) _ (sub107.subset hh))
  have hm107 : (ks107.map (fun c=>420/c)).sum%107=0 := Nat.mod_eq_zero_of_dvd (by simpa [ks107, Function.comp_def] using hh107)
  have hb107 := row292_107 ks107 sub107 hm107
  have h498 : 498∉xs := by
    intro h
    have hj : 6∈ks83 := (rowMem 83 6 (by decide)).mpr (by simpa using h)
    have hh := sublist_conditional_mark ks83 [4,5,6,7,8,9,10] (fun c=>2520/c) 6 sub83 hj (by decide)
    exact compact83_forced _ (by simpa [flags83] using hh) hm83
  have h497 : 497∈xs := hg.resolve_right h498
  have hf71 : (ks71.map (fun c=>27720/c)).sum≤13277 := by
    have hj : 7∈ks71 := (rowMem 71 7 (by decide)).mpr (by simpa using h497)
    have hh := sublist_conditional_mark ks71 [5,6,7,8,9,10,11] (fun c=>27720/c) 7 sub71 hj (by decide)
    exact compact71_forced _ (by simpa [flags71] using hh) hm71
  let D : Nat := 1402082258373896614842203121572637869462923884259951452379582804757949472828606805085279305644562337919589880753351459468871345498056115695177604597876913682167808284294238350699944228852409136281159083680264905620178854636797968972458738950471144852033470216900078895845595304353660855565197554239751181786892248942698830206887516577448671781469175319884410162880000
  let free : List Nat := [293, 294, 297, 298, 299, 300, 302, 304, 306, 307, 308, 309, 311, 312, 313, 314, 315, 316, 317, 319, 320, 322, 323, 324, 325, 326, 327, 330, 331, 334, 336, 337, 338, 339, 340, 342, 343, 345, 346, 347, 348, 349, 350, 351, 352, 353, 357, 358, 359, 360, 361, 362, 363, 364, 367, 368, 373, 374, 375, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 405, 406, 408, 409, 411, 412, 414, 416, 417, 418, 419, 420, 421, 422, 425, 429, 431, 432, 433, 435, 436, 437, 439, 440, 441, 442, 443, 446, 447, 448, 449, 450, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 466, 467, 468, 471, 474, 475, 476, 478, 479, 480, 482, 483, 484, 485, 486, 487, 489, 490, 491, 493, 494, 495, 499, 500, 501, 502, 503, 504, 506, 507, 508, 509, 510, 512, 513, 514, 515, 519, 520, 521, 522, 523, 524, 525, 526, 528, 529, 532, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 550, 551, 552, 553, 554, 556, 557, 560, 561, 562, 563, 565, 566, 567, 569, 570, 571, 572, 573, 575, 576, 577, 578, 579, 580, 582, 585, 586, 587, 588, 591, 593, 594, 595, 596, 597, 598, 599, 600, 601, 604, 605, 607, 608, 609, 612, 613, 614, 616, 617, 618, 619, 621, 622, 624, 625, 626, 627, 628, 630, 631, 632, 633, 634, 635, 637, 638, 640, 641, 643, 644, 646, 647, 648, 650, 652, 653, 654, 655, 659, 660, 661, 662, 663, 665, 667, 668, 669, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 683, 684, 685, 686, 687, 690, 691, 692, 693, 694, 695, 696, 698, 699, 700, 701, 702, 704, 706, 709, 711, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 733, 734, 735, 736, 739, 741, 743, 745, 746, 748, 750, 751, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 768, 769, 770, 771, 772, 773, 776, 778, 780, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 794, 796, 797, 798, 800, 802, 805, 807, 809, 810, 811, 812, 813, 815, 816, 818, 819, 821, 822, 823, 824, 825, 827, 828, 829, 831, 832, 833, 834, 835, 836, 838, 839, 840, 841, 842, 843]
  let bit : Nat→Bool := fun n=>decide (n∈xs)
  let w : Nat→Nat := fun d=>D/d
  have hfree := bounded_bool_sum bit w free
  have hfv : (free.map w).sum=1092005804418619077890887455628742861912246884552818806687037459452317894497623052568372591813995276303949221368179180614256581398528192330467550604532855139800734567676686516986332176693185157184151617501037372836401233742211311849961577625436813119609556208560693875307294693517371361867217535051754246224691340587716579934264366712399874926160229233051528089543313 := by decide +kernel
  rw [hfv] at hfree
  have hrow31 : (([310, 341, 372, 403, 434, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 837] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤45793295537208629923972987203699312995649783499322104594130028308810286551129531329671488411001672782540837275924429177362857351539212907745182318787093012150470522396882463465161917025527477679497518109898255334083878007434331432722300485874888410175348695658754357262689622635547943154703627334263388947453565876753216462466332719134004329182279577116717010639200 := by
    have hh := mem_weight_sum_eq ks31 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (fun c=>80313433200/c) ((by decide : ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Nat).Nodup).sublist sub31) sub31 (by decide)
    have hb := hb31
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 563149377949205290500319088135227167204381431512446016829932563132057381865874866150109793252499109917344751059552296209296888668358760290570365409177625103879765282104054949094418832319769124123494812210023755752858111330809050425516121645581959777041370947828454365025160233357896522477266526381707013473923156671234786181603559375125913147293607986400 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks31,rowMem 31 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hrow37 : (([296, 333, 370, 407, 444, 481, 518, 555, 592, 629, 666, 703, 740, 777, 814] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤36869310710977553190379130907914943891652712661988763531997152069873595865562700427345855019576693041676024006252563826978040996880763441995490828712407494058331773819705696518417022841043321022379024037336095062854431626313528242421905993800352475123655658231054686902346662770570523044704366286376386812381592395824160593301779066057775062950736200583514749372000 := by
    have hh := mem_weight_sum_eq ks37 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (fun c=>232792560/c) ((by decide : ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] : List Nat).Nodup).sublist sub37) sub37 (by decide)
    have hb := hb37
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 162780610734236502213538179665033906844617821892584058108003480072901451325825180904741195644202107582864921961673292106984600656975593008314866433814991905026867288975753180555805659774592723851372351799627136966941013531973048494618781648635109724742093575325008633349840235020613602916063932423036662408205625962131244276006758581539774084062301011204000 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks37,rowMem 37 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hrow41 : (([328, 369, 410, 451, 492, 533, 574, 615, 656, 697, 738, 779, 820] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤28012095700879712785139140173821071583169318318761561399073745088223443699853829852111056986490672136323544695502279813665221259594621928690108499242727698451831781483037371924584497509112696773218076361406522878006250470714108431139775728348015154753402806936528974294705089599114066136334759748780629244232880856496446496643073390267721669363768127332504947860000 := by
    have hh := mem_weight_sum_eq ks41 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (fun c=>232792560/c) ((by decide : ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List Nat).Nodup).sublist sub41) sub41 (by decide)
    have hb := hb41
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 146899575540652453217095430429420842762216083171356345121856799090179358513549553499400591191109219038195173477607605072156834739221876617259757513442797572829124138831777260501580717357559287378067732111858635799434573187390312056119388317060952678425791763098178522779124114530797641655960134137862353880575808795094049712493904085779796124641588717428000 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks41,rowMem 41 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hrow43 : (([301, 344, 387, 430, 473, 516, 559, 602, 645, 688, 731, 774, 817] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤31903612650326288004618121655517719987624870102486128680409543796634983266594988100962785046535528840082811112487929834846938112985018140601689970050855875839243254703078260996086393295793234570269043408917234222686343347890411562599058556494053486279485813384346347738003912075397655523038082974147009136607922368438900557764848828391922420061240703329067530716000 := by
    have hh := mem_weight_sum_eq ks43 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (fun c=>232792560/c) ((by decide : ([7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] : List Nat).Nodup).sublist sub43) sub43 (by decide)
    have hb := hb43
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 140067037143412804230253782502471036122113009535479305813863459597612876722221667290126145089197162338744235176323530417637912193211556774596512977933830243860327667258206225129414172364184436802343651548516373669228313969372158006997556302313931623615289820628495800789397411529365193206845709294240849048921120013926884609587210872487712583960584591036000 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks43,rowMem 43 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hrow47 : (([329, 376, 423, 470, 517, 564, 611, 658, 705, 752, 799] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤22585990425853229684645879455902882762327320313378338830789982743977957292069215516483645158360207491461924902245546737198352094062092772811926947193571661463492416168076516888148452238007090232301388835508762840285098932086280968712184980595751459279759947300213558636873350931771010285703107454661326479833803710490528108977084120690669163312877574458677436440000 := by
    have hh := mem_weight_sum_eq ks47 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (fun c=>12252240/c) ((by decide : ([7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] : List Nat).Nodup).sublist sub47) sub47 (by decide)
    have hb := hb47
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 2434782326514218320342922134138698649186517633840140273402690350877653623022448982468788522082427268739447662533113284068301580039443444358411725595147644877316759662764989062355986783436993295053505602449742069952330478999511767908872414872137917797738123052201724877551865642967901337233892436029676035595075639391026909064526623038775769810548885337796000 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks47,rowMem 47 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hrow53 : (([318, 371, 424, 477, 530, 583, 636, 689, 742, 795] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤21866195726665831322602901385387459280668310105286178161763945395547996551495088923796397207576979518004481989770882457029240097955032107356249688755878163208411262508973303171644151865219611904484720974256545592145091472579655304765285028587101326641214625982291162711322692891740409613376651833797873353430831499217358823850338115121715882483785007486264804960000 := by
    have hh := mem_weight_sum_eq ks53 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (fun c=>360360/c) ((by decide : ([6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).Nodup).sublist sub53) sub53 (by decide)
    have hb := hb53
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 73410984108862658035999803214219630969812361865595172771650927937782839426224027811040076571466391989540327636375755244172564620811898567636640330208413896489663810209404764559337110942119156330103810428579015618562718970589052926761851301239177219637462653536195402911846816933258610130184153071234383110960959844280396239341764973886107172778436203203736000 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks53,rowMem 53 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hrow59 : (([295, 354, 413, 472, 531, 590, 649, 708, 767, 826] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤22963396295156892609608954444227185885143125665729363614009040164506098869559433243460202192014116212680151726624154494908643248777686743348146915131173117305345777816363066782748004325360524814994452524922087559580129870314079289808667658135422069365916142802043139203243155417624892800382384185600542443407254005049973626043540134421417640288131514979347843216000 := by
    have hh := mem_weight_sum_eq ks59 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (fun c=>360360/c) ((by decide : ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14] : List Nat).Nodup).sublist sub59) sub59 (by decide)
    have hb := hb59
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 65945460301181709761152365599214244769492460658924477235550833571228652365930058881103797598096928397383684147930763185443151269542891933639693855949931127355121727815228008841438421693768055686364439876520132674302103482054572968108103711282650722725178315888446717869964089787503497235589154453820717031880184266895949164154466840948536951817917267284712000 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks59,rowMem 59 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hrow61 : (([305, 366, 427, 488, 549, 610, 671, 732, 793] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤22656024504693084660412223268169248290272521306598116625614137729230602120881833239015377391409386429419946374810649207701292720710347324045452302068590488320743555443016289033538059841845871907440307870657627221185207765984222925204315786737133634347294086671687089051251252795125338999767303136691284081321660466181971606989416164475756509555708202596533800584000 := by
    have hh := mem_weight_sum_eq ks61 [5, 6, 7, 8, 9, 10, 11, 12, 13] (fun c=>360360/c) ((by decide : ([5, 6, 7, 8, 9, 10, 11, 12, 13] : List Nat).Nodup).sublist sub61) sub61 (by decide)
    have hb := hb61
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 63783314061798702883737533940223613793443527522566297654057363618073614583440548753854492758815061892551432208654344720346654506607059411225277663951572729736921015427843483961391260326759266975336097585486685701374165662970816477350460966650432666242385584219973054988981660614142726834422296930744627948867719208964934437460877764196125904217329815898328000 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks61,rowMem 61 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hrow67 : (([335, 402, 469, 536, 603, 670, 737, 804] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤17854799322005249099541764138352855985584853215864461136002623740243728856727929372117734303482341460520029866736402063221918649380007533924880751192299802662526562927700798621828294112009394845138858461007702441699968819869757685688237187933488965828564754205112837310010647274056359380032999157526412957098591770446345132143986051653657328241652918034603058712000 := by
    have hh := mem_weight_sum_eq ks67 [5, 6, 7, 8, 9, 10, 11, 12] (fun c=>27720/c) ((by decide : ([5, 6, 7, 8, 9, 10, 11, 12] : List Nat).Nodup).sublist sub67) sub67 (by decide)
    have hb := hb67
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 754927881358304050549311409173094414002995780976045881189067005210930990517438136743382279966273792250646055842729781540819358563274598703009629664382047383304154704989251981811690588643583562857336199780461817331189751802027723381177843978414822452689727884872218397108394878612166901189505693523589402439583601980734224013529493537425788687228993194139912000 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks67,rowMem 67 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hrow71 : (([355, 426, 497, 568, 639, 710, 781] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤9458491425538191449332322645529699913043534139848878845417820508287754380192982415257836585697444343108344433653561432924925743439267447150007650065042671665417754298810338080118671385115458459039565247049406109342476400327605346242777207205559310509749600669564024297371079434131839105003316834157051623165542949216619092665511024530407706462292055729378957448000 := by
    have hh := mem_weight_sum_eq ks71 [5, 6, 7, 8, 9, 10, 11] (fun c=>27720/c) ((by decide : ([5, 6, 7, 8, 9, 10, 11] : List Nat).Nodup).sublist sub71) sub71 (by decide)
    have hb := hf71
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 712396733112765794180336118515455292087334046836550338586866047170878540347441621997276236024511888461877263964266131876547845404780255114107678697374608094103920637102533560301172809001691531147063737820999179735066385503321936148435430233152015553946644623752656797271302209394580033516857485437753379766931004686044971956429240380387716085131585126864424000 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks71,rowMem 71 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hrow73 : (([292, 365, 438, 511, 584, 657, 730, 803] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤11532278315629452676191281086528190268309763550190076881044187571602181811144384976891907708764798450420869149053540142817556521412582769787175102753100155827354267273415813274155385432119382506208667787846334721551254648527775502370872744614264827787288283169308008234227840165679461582570888974266351711667079103857696006030676543277716347986110100033681295712000 := by
    have hh := mem_weight_sum_eq ks73 [4, 5, 6, 7, 8, 9, 10, 11] (fun c=>27720/c) ((by decide : ([4, 5, 6, 7, 8, 9, 10, 11] : List Nat).Nodup).sublist sub73) sub73 (by decide)
    have hb := hb73
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 692879014397347553243888553624620900523297497608151699173527251357977758420114454271323462434799233983469667691272539222395849640265727576734865582378043488786005003209313462758674923823562996047144183360149887139585114667614485842998843103476617867537147510773131953510444614616646333968450431042198492650028785379577986423376384479555175918415651287772248000 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks73,rowMem 73 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hrow83 : (([332, 415, 498, 581, 664, 747, 830] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤10014873274099261534587165154090270496163742030428224659854162891128210520204334322037709326032588127997070576809653281920509610700400826394125747127692240586912916316387416790713887348945779544865422026287606468715563247405699778374705278217651034657381930120714849256039966459669006111179982530283937012763516063876420215763482261267490512724779823713460072592000 := by
    have hh := mem_weight_sum_eq ks83 [4, 5, 6, 7, 8, 9, 10] (fun c=>2520/c) ((by decide : ([4, 5, 6, 7, 8, 9, 10] : List Nat).Nodup).sublist sub83) sub83 (by decide)
    have hb := hb83
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 6703395765796025123552319380247838350845878199751154390799305817354893253148818153974370365483660058900314977784239144525106834471486496917085506778910468933676650814181671211990553781088205853323575653472293486422733097326438941348530976049297881296775053628323192273119120789604421761164646941287775778288832706744591844553870322133527786295033349205796568000 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks83,rowMem 83 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hrow89 : (([356, 445, 534, 623, 712, 801] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤11684018819782471790351692679771982245524365702166262103163190039649578940238390042377327547038019482663249006277928828907261212483800964126480038315640947351398402369118652922499535240436742802342992364002207546834823788639983074770489491253926207100278918474167324132046627536280507129709979618664593181557435407855823585057395971478738931512243127665703418024000 := by
    have hh := mem_weight_sum_eq ks89 [4, 5, 6, 7, 8, 9] (fun c=>2520/c) ((by decide : ([4, 5, 6, 7, 8, 9] : List Nat).Nodup).sublist sub89) sub89 (by decide)
    have hb := hb89
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 6251481444506405452301601219781691945170875175048829375689240256634338651812942772807558880170154886390181383776312910062740081585768306113686483849995156421293955253675041692081078245284506582312997519530341116551537607619038563280090685529120496040812690462368819760324573320642325912097367372212195388741270951233720484246867828506548384971772673978439496000 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks89,rowMem 89 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hrow101 : (([303, 404, 505, 606, 707, 808] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤8345727728416051278822637628408558746803118358690187216545135742606842100170278601698091105027156773330892147341377734933758008917000688661771455939743533822427430263656180658928239457454816287387851688573005390596302706171416481978921065181375862214484941767262374380033305383057505092649985441903280843969596719897016846469568551056242093937316519761216727160000 := by
    have hh := mem_weight_sum_eq ks101 [3, 4, 5, 6, 7, 8] (fun c=>840/c) ((by decide : ([3, 4, 5, 6, 7, 8] : List Nat).Nodup).sublist sub101) sub101 (by decide)
    have hb := hb101
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 16526193521615943126381460650313977716441818532059776666426011371498697228059957627124932881241894600655231974933421257294570314687130076557963279088601057074113723294368674572135127638524388687896736016976248298210500408260230657384002109270051212305910775776757176990164961154569317015148486023570853156375439049301023458355581289220281374133300039131122232000 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks101,rowMem 101 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hrow107 : (([321, 428, 535, 642, 749] : List Nat).map (fun d=>if bit d then w d else 0)).sum≤6676582182732841023058110102726846997442494686952149773236108594085473680136222881358472884021725418664713717873102187947006407133600550929417164751794827057941944210924944527142591565963853029910281350858404312477042164937133185583136852145100689771587953413809899504026644306446004074119988353522624675175677375917613477175654840844993675149853215808973381728000 := by
    have hh := mem_weight_sum_eq ks107 [3, 4, 5, 6, 7] (fun c=>420/c) ((by decide : ([3, 4, 5, 6, 7] : List Nat).Nodup).sublist sub107) sub107 (by decide)
    have hb := hb107
    rw [hh] at hb
    have hmul := Nat.mul_le_mul_left 31198982162302995434850981788443210268422872368935279314187423336848007851103845239992863944026754292825765036790197139939282276325236219296341891363527229242719365471611890313750427878335761822010660518029926693817954041762304605528676879182713503605551184176681773383302076198345813430467235296834694743811576522979502229792779630116792874532024372939127952000 hb
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc, Nat.mul_add, mul_ite, Nat.mul_zero] at hmul
    simp only [ks107,rowMem 107 _ (by decide)] at hmul
    norm_num at hmul
    simpa [bit,w,D,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hmul
  have hp : (List.range' 292 552).Perm (free ++ [310, 341, 372, 403, 434, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 837] ++ [296, 333, 370, 407, 444, 481, 518, 555, 592, 629, 666, 703, 740, 777, 814] ++ [328, 369, 410, 451, 492, 533, 574, 615, 656, 697, 738, 779, 820] ++ [301, 344, 387, 430, 473, 516, 559, 602, 645, 688, 731, 774, 817] ++ [329, 376, 423, 470, 517, 564, 611, 658, 705, 752, 799] ++ [318, 371, 424, 477, 530, 583, 636, 689, 742, 795] ++ [295, 354, 413, 472, 531, 590, 649, 708, 767, 826] ++ [305, 366, 427, 488, 549, 610, 671, 732, 793] ++ [335, 402, 469, 536, 603, 670, 737, 804] ++ [355, 426, 497, 568, 639, 710, 781] ++ [292, 365, 438, 511, 584, 657, 730, 803] ++ [332, 415, 498, 581, 664, 747, 830] ++ [356, 445, 534, 623, 712, 801] ++ [303, 404, 505, 606, 707, 808] ++ [321, 428, 535, 642, 749]) := by decide +kernel
  have hslt : ((List.range' 292 552).map (fun d=>if bit d then w d else 0)).sum<D := by
    rw [(hp.map (fun d=>if bit d then w d else 0)).sum_eq]
    simp only [List.map_append,List.sum_append]
    dsimp [D] at *
    omega
  have hn : (List.range' 292 552).Nodup := by decide +kernel
  have hmem := mem_weight_sum_eq xs (List.range' 292 552) w (hn.sublist hs) hs hn
  have hDpos : 0<D := by decide
  have hd : ∀ d∈xs,d∣D := fun d hd => (show ∀ d∈List.range' 292 552,d∣D by decide +kernel) d (hs.subset hd)
  have hsum := unitSum_of_common_multiple xs D hDpos hpos hd
  have hone := (unitSum_one_iff xs hpos).mpr he
  rw [hone] at hsum
  have hcross := (Rat.divInt_eq_divInt_iff (by decide : (1:Int)≠0) (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hDpos))).mp (show Rat.divInt 1 1 = Rat.divInt (↑((xs.map fun d=>D/d).sum)) (↑D) from hsum)
  simp at hcross
  have heq : (xs.map w).sum=D := by exact_mod_cast hcross.symm
  rw [heq] at hmem
  have hh : D=((List.range' 292 552).map (fun d=>if bit d then w d else 0)).sum := by simpa [bit] using hmem
  omega
#print axioms compact292_actual
end Erdos287
