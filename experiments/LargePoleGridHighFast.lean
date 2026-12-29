import LargePoleGridData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def lpFactor (d:ℕ) : ℕ := ([9,2,11,3,5,2,3,8,1,2,1,4,3,2,5,3,19,2,7,4,1,2,1,8,3,2,1,4,1,2,3,13,17,2,5,4,27,2,1,3,1,2,3,4,5,2,7,16,3,2,23,3,1,2,5,8,1,2,1,4,3,2,1,27,5,2,3,4,11,2,13,8,9,2,7,3,1,2,3,5,1,2,1,4,3,2,1,3,7,2,11,4,19,2,5,7,3,2,29,4,17,2,3,8,5,2,1,4,9,2,1,3,11,2,3,4,7,2,1,5,3,2,13,3,25,2,9,29,1,2,19,4,3,2,5,8,1,2,3,4,1,2,23,16,5,2,1,3,13,2,3,7,1,2,5,4,3,2,7,3,1,2,9,4,5,2,1,8,3,2,1,4,7,2,3,16,1,2,11,4,9,2,1,3,5,2,3,4,23,2,1,31,3,2,5,3,1,2,27,8,7,2,17,4,3,2,19,7,1,2,3,4,1,2,5,8,9,2,1,3,1,2,3,1,25,2,13,4,3,2,1,3,1,2,5,4,17,2,1,5,3,2,7,4,5,2,3,8,1,2,1,4,13,2,5,3,7,2,3,4,1,2,1,7,3,2,11,3,1,2,7,16,29,2,25,4,3,2,13,5,23,2,3,4,5,2,1,17,9,2,1,3,1,2,3,8,1,2,7,4,3,2,1,3,5,2,27,4,1,2,11,8,3,2,5,4,1,2,3,5,19,2,1,4,9,2,23,3,1,2,3,4,11,2,5,16,3,2,17,3,7,2,9,8,5,2,31,4,3,2,1,9,1,2,3,4,13,2,19,5,27,2,1,3,5,2,3,16,7,2,1,4,3,2,25,3,11,2,9,4,1,2,7,32,3,2,1,4,29,2,3,8,1,2,5,4,7,2,11,3,1,2,3,4,5,2,17,8,3,2,7,3,1,2,5,19,1,2,23,4,3,2,1,8,25,2,3,4,1,2,1,7,9,2,5,3,1,2,3,5,17,2,11,4,3,2,29,3,1,2,9,4,7,2,5,8,3,2,1,4,13,2,3,16,5,2,7,4,27,2,31,3,19,2,3,4,1,2,1,5,3,2,1,3,5,2,9,7,1,2,1,4,3,2,5,16,1,2,3,4,1,2,1,8,5,2,1,3,7,2,3,32,13,2,5,4,3,2,1,3,1,2,27,4,25,2,1,16,3,2,1,4,31,2,3,8,7,2,13,4,9,2,17,3,5,2,3,4,19,2,7,8,3,2,5,3,23,2,9,5,1,2,29,4,3,2,1,8,1,2,3,4,1,2,11,32,17,2,7,3,1,2,3,8,5,2,19,4,3,2,13,3,7,2,5,4,11,2,1,7,3,2,23,4,5,2,3,11,1,2,17,4,9,2,5,3,13,2,3,4,29,2,1,16,3,2,1,3,1,2,27,8,1,2,5,4,3,2,1,5,11,2,3,4,5,2,1,8,7,2,1,3,1,2,3,7,31,2,1,4,3,2,7,3,5,2,9,4,13,2,1,23,3,2,25,4,7,2,3,5,1,2,1,4,5,2,1,3,1,2,3,4,1,2,5,8,3,2,1,3,19,2,9,32,5,2,11,4,3,2,1,7,17,2,3,4,37,2,31,5,9,2,1,3,25,2,3,8,11,2,1,4,3,2,5,3,29,2,19,4,23,2,1,8,3,2,7,4,1,2,3,16,1,2,5,4,9,2,1,3,7,2,3,4,5,2,1,32,3,2,1,3,13,2,7,8,19,2,1,4,3,2,1,9,5,2,3,4,7,2,37,8,27,2,5,3,1,2,3,25] : List ℕ)[d-801]?.getD 1
def lpExcludedList : List ℕ := [809,811,821,823,827,829,839,841,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,961,967,971,977,983,991,997,1009,1013,1019,1021,1024,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1331,1361,1367,1369,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597]
theorem lp_excluded_eq : lpExcludedList.toFinset=lpH := by decide +kernel
def lpGoodFactor (n:ℕ) : Bool :=
  let u:=lpFactor n
  let v:=n/u
  decide (0<u ∧ 0<v ∧ u≤800 ∧ v≤800 ∧ u.Coprime v ∧ u*v=n)
def lpGood (n:ℕ) : Bool := lpExcludedList.contains n || lpGoodFactor n
theorem lp_checked_0 : ((List.range 100).map (fun n=>n+801)).all lpGood = true := by decide +kernel
theorem lp_checked_1 : ((List.range 100).map (fun n=>n+901)).all lpGood = true := by decide +kernel
theorem lp_checked_2 : ((List.range 100).map (fun n=>n+1001)).all lpGood = true := by decide +kernel
theorem lp_checked_3 : ((List.range 100).map (fun n=>n+1101)).all lpGood = true := by decide +kernel
theorem lp_checked_4 : ((List.range 100).map (fun n=>n+1201)).all lpGood = true := by decide +kernel
theorem lp_checked_5 : ((List.range 100).map (fun n=>n+1301)).all lpGood = true := by decide +kernel
theorem lp_checked_6 : ((List.range 100).map (fun n=>n+1401)).all lpGood = true := by decide +kernel
theorem lp_checked_7 : ((List.range 100).map (fun n=>n+1501)).all lpGood = true := by decide +kernel
theorem lp_good_of_range (d:ℕ) (hl:800<d) (hu:d≤1600) : lpGood d = true := by
  by_cases h0:d<901
  · have he:d-801+801=d:=by omega
    have hm:d∈(List.range 100).map (fun n=>n+801):=List.mem_map.mpr ⟨d-801,List.mem_range.mpr (by omega),he⟩
    exact List.all_eq_true.mp lp_checked_0 d hm
  by_cases h1:d<1001
  · have he:d-901+901=d:=by omega
    have hm:d∈(List.range 100).map (fun n=>n+901):=List.mem_map.mpr ⟨d-901,List.mem_range.mpr (by omega),he⟩
    exact List.all_eq_true.mp lp_checked_1 d hm
  by_cases h2:d<1101
  · have he:d-1001+1001=d:=by omega
    have hm:d∈(List.range 100).map (fun n=>n+1001):=List.mem_map.mpr ⟨d-1001,List.mem_range.mpr (by omega),he⟩
    exact List.all_eq_true.mp lp_checked_2 d hm
  by_cases h3:d<1201
  · have he:d-1101+1101=d:=by omega
    have hm:d∈(List.range 100).map (fun n=>n+1101):=List.mem_map.mpr ⟨d-1101,List.mem_range.mpr (by omega),he⟩
    exact List.all_eq_true.mp lp_checked_3 d hm
  by_cases h4:d<1301
  · have he:d-1201+1201=d:=by omega
    have hm:d∈(List.range 100).map (fun n=>n+1201):=List.mem_map.mpr ⟨d-1201,List.mem_range.mpr (by omega),he⟩
    exact List.all_eq_true.mp lp_checked_4 d hm
  by_cases h5:d<1401
  · have he:d-1301+1301=d:=by omega
    have hm:d∈(List.range 100).map (fun n=>n+1301):=List.mem_map.mpr ⟨d-1301,List.mem_range.mpr (by omega),he⟩
    exact List.all_eq_true.mp lp_checked_5 d hm
  by_cases h6:d<1501
  · have he:d-1401+1401=d:=by omega
    have hm:d∈(List.range 100).map (fun n=>n+1401):=List.mem_map.mpr ⟨d-1401,List.mem_range.mpr (by omega),he⟩
    exact List.all_eq_true.mp lp_checked_6 d hm
  have he:d-1501+1501=d:=by omega
  have hm:d∈(List.range 100).map (fun n=>n+1501):=List.mem_map.mpr ⟨d-1501,List.mem_range.mpr (by omega),he⟩
  exact List.all_eq_true.mp lp_checked_7 d hm
theorem lp_factor_cert (d:ℕ) (hd:800 < d) (hM:d ≤ 1600) (hA:d∈lpA) :
    0 < lpFactor d ∧ 0 < d/lpFactor d ∧ lpFactor d ≤ 800 ∧ d/lpFactor d ≤ 800 ∧
      (lpFactor d).Coprime (d/lpFactor d) ∧ lpFactor d*(d/lpFactor d)=d := by
  have hnot : d∉lpExcludedList := by
    intro hm
    have ht:d∈lpExcludedList.toFinset:=List.mem_toFinset.mpr hm
    rw [lp_excluded_eq] at ht
    exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_union_left _ ht)
  have h:=lp_good_of_range d hd hM
  simp [lpGood,List.contains_iff_mem,hnot,lpGoodFactor] at h
  exact ⟨h.1,Nat.div_pos h.2.1.2 h.2.1.1,h.2.2⟩

theorem lp_high : Nat.lcmUpto 1600/Nat.lcmUpto 800 ∣ ∑ d∈lpA,Nat.lcmUpto 1600/d := by
  apply Finset.dvd_sum
  intro d hd
  have hb : d∈Finset.Icc 350 1600 := (Finset.mem_sdiff.mp hd).1
  have hd0 : 0 < d := by have h:350 ≤ d:=(Finset.mem_Icc.mp hb).1; omega
  have hM := (Finset.mem_Icc.mp hb).2
  have hD : d∣Nat.lcmUpto 800 := by
    by_cases h:d ≤ 800
    · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd0,h⟩)
    · obtain ⟨hu,hv,huB,hvB,hcop,he⟩:=lp_factor_cert d (by omega) hM hd
      have h1:lpFactor d∣Nat.lcmUpto 800:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hu,huB⟩)
      have h2:d/lpFactor d∣Nat.lcmUpto 800:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hv,hvB⟩)
      rw [←he]
      exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hdiv:=Nat.lcmUpto_dvd_lcmUpto (show 800 ≤ 1600 by decide)
  obtain ⟨k,hk⟩:=hD
  let L:=Nat.lcmUpto 1600
  let Q:=Nat.lcmUpto 800
  have hEq:L=(L/Q*k)*d:=by
    calc
      L = (L/Q)*Q := (Nat.div_mul_cancel hdiv).symm
      _ = (L/Q)*(d*k) := by exact congrArg (fun a=>L/Q*a) hk
      _ = _ := by ring
  change L/Q∣L/d
  conv_rhs => rw [hEq]
  rw [Nat.mul_div_cancel _ hd0]
  exact dvd_mul_right _ _

#print axioms lp_high
end Erdos287
