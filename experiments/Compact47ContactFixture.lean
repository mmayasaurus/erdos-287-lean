import CompactPrimeFactorProduct
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def c47X : ℕ→ℕ := fun i=> ([1522, 1486, 1453, 1438, 1381, 1366, 1321, 1318, 1306, 1282, 1237, 1213, 1201, 1186, 1153, 1093, 1018, 997, 982, 1401, 1346, 886, 877, 862, 1262, 838, 1226, 1531, 757, 1492, 733, 1436, 1046, 1041, 1555, 921, 586, 562, 1108, 541, 1051, 1285, 502, 1446, 1433, 1398, 457] : List ℕ)[i]?.getD 0
def c47P : ℕ→ℕ := fun i=> ([761, 743, 1453, 719, 1381, 683, 1321, 659, 653, 641, 1237, 1213, 1201, 593, 1153, 1093, 509, 997, 491, 467, 673, 443, 877, 431, 631, 419, 613, 1531, 757, 373, 733, 359, 523, 347, 311, 307, 293, 281, 277, 541, 1051, 257, 251, 241, 1433, 233, 457] : List ℕ)[i]?.getD 0
def c47Q : ℕ→ℕ := fun i=> ([1523, 1487, 727, 1439, 691, 1367, 661, 1319, 1307, 1283, 619, 607, 601, 1187, 577, 547, 1019, 499, 983, 701, 449, 887, 439, 863, 421, 839, 409, 383, 379, 1493, 367, 479, 349, 521, 389, 461, 587, 563, 1109, 271, 263, 643, 503, 1447, 239, 1399, 229] : List ℕ)[i]?.getD 0
def c47I : Finset ℕ := Finset.range 47
def c47PairOK (i j:ℕ) : Bool := decide (i=j ∨ (c47P i≠c47P j ∧ c47P i≠c47Q j ∧ c47Q i≠c47P j ∧ c47Q i≠c47Q j))
theorem c47_sep_0 : (List.range 47).all (c47PairOK 0) = true := by decide +kernel
theorem c47_sep_1 : (List.range 47).all (c47PairOK 1) = true := by decide +kernel
theorem c47_sep_2 : (List.range 47).all (c47PairOK 2) = true := by decide +kernel
theorem c47_sep_3 : (List.range 47).all (c47PairOK 3) = true := by decide +kernel
theorem c47_sep_4 : (List.range 47).all (c47PairOK 4) = true := by decide +kernel
theorem c47_sep_5 : (List.range 47).all (c47PairOK 5) = true := by decide +kernel
theorem c47_sep_6 : (List.range 47).all (c47PairOK 6) = true := by decide +kernel
theorem c47_sep_7 : (List.range 47).all (c47PairOK 7) = true := by decide +kernel
theorem c47_sep_8 : (List.range 47).all (c47PairOK 8) = true := by decide +kernel
theorem c47_sep_9 : (List.range 47).all (c47PairOK 9) = true := by decide +kernel
theorem c47_sep_10 : (List.range 47).all (c47PairOK 10) = true := by decide +kernel
theorem c47_sep_11 : (List.range 47).all (c47PairOK 11) = true := by decide +kernel
theorem c47_sep_12 : (List.range 47).all (c47PairOK 12) = true := by decide +kernel
theorem c47_sep_13 : (List.range 47).all (c47PairOK 13) = true := by decide +kernel
theorem c47_sep_14 : (List.range 47).all (c47PairOK 14) = true := by decide +kernel
theorem c47_sep_15 : (List.range 47).all (c47PairOK 15) = true := by decide +kernel
theorem c47_sep_16 : (List.range 47).all (c47PairOK 16) = true := by decide +kernel
theorem c47_sep_17 : (List.range 47).all (c47PairOK 17) = true := by decide +kernel
theorem c47_sep_18 : (List.range 47).all (c47PairOK 18) = true := by decide +kernel
theorem c47_sep_19 : (List.range 47).all (c47PairOK 19) = true := by decide +kernel
theorem c47_sep_20 : (List.range 47).all (c47PairOK 20) = true := by decide +kernel
theorem c47_sep_21 : (List.range 47).all (c47PairOK 21) = true := by decide +kernel
theorem c47_sep_22 : (List.range 47).all (c47PairOK 22) = true := by decide +kernel
theorem c47_sep_23 : (List.range 47).all (c47PairOK 23) = true := by decide +kernel
theorem c47_sep_24 : (List.range 47).all (c47PairOK 24) = true := by decide +kernel
theorem c47_sep_25 : (List.range 47).all (c47PairOK 25) = true := by decide +kernel
theorem c47_sep_26 : (List.range 47).all (c47PairOK 26) = true := by decide +kernel
theorem c47_sep_27 : (List.range 47).all (c47PairOK 27) = true := by decide +kernel
theorem c47_sep_28 : (List.range 47).all (c47PairOK 28) = true := by decide +kernel
theorem c47_sep_29 : (List.range 47).all (c47PairOK 29) = true := by decide +kernel
theorem c47_sep_30 : (List.range 47).all (c47PairOK 30) = true := by decide +kernel
theorem c47_sep_31 : (List.range 47).all (c47PairOK 31) = true := by decide +kernel
theorem c47_sep_32 : (List.range 47).all (c47PairOK 32) = true := by decide +kernel
theorem c47_sep_33 : (List.range 47).all (c47PairOK 33) = true := by decide +kernel
theorem c47_sep_34 : (List.range 47).all (c47PairOK 34) = true := by decide +kernel
theorem c47_sep_35 : (List.range 47).all (c47PairOK 35) = true := by decide +kernel
theorem c47_sep_36 : (List.range 47).all (c47PairOK 36) = true := by decide +kernel
theorem c47_sep_37 : (List.range 47).all (c47PairOK 37) = true := by decide +kernel
theorem c47_sep_38 : (List.range 47).all (c47PairOK 38) = true := by decide +kernel
theorem c47_sep_39 : (List.range 47).all (c47PairOK 39) = true := by decide +kernel
theorem c47_sep_40 : (List.range 47).all (c47PairOK 40) = true := by decide +kernel
theorem c47_sep_41 : (List.range 47).all (c47PairOK 41) = true := by decide +kernel
theorem c47_sep_42 : (List.range 47).all (c47PairOK 42) = true := by decide +kernel
theorem c47_sep_43 : (List.range 47).all (c47PairOK 43) = true := by decide +kernel
theorem c47_sep_44 : (List.range 47).all (c47PairOK 44) = true := by decide +kernel
theorem c47_sep_45 : (List.range 47).all (c47PairOK 45) = true := by decide +kernel
theorem c47_sep_46 : (List.range 47).all (c47PairOK 46) = true := by decide +kernel
theorem c47_pair_ok (i:ℕ) (hi:i<47) : (List.range 47).all (c47PairOK i)=true := by
  interval_cases i
  · exact c47_sep_0
  · exact c47_sep_1
  · exact c47_sep_2
  · exact c47_sep_3
  · exact c47_sep_4
  · exact c47_sep_5
  · exact c47_sep_6
  · exact c47_sep_7
  · exact c47_sep_8
  · exact c47_sep_9
  · exact c47_sep_10
  · exact c47_sep_11
  · exact c47_sep_12
  · exact c47_sep_13
  · exact c47_sep_14
  · exact c47_sep_15
  · exact c47_sep_16
  · exact c47_sep_17
  · exact c47_sep_18
  · exact c47_sep_19
  · exact c47_sep_20
  · exact c47_sep_21
  · exact c47_sep_22
  · exact c47_sep_23
  · exact c47_sep_24
  · exact c47_sep_25
  · exact c47_sep_26
  · exact c47_sep_27
  · exact c47_sep_28
  · exact c47_sep_29
  · exact c47_sep_30
  · exact c47_sep_31
  · exact c47_sep_32
  · exact c47_sep_33
  · exact c47_sep_34
  · exact c47_sep_35
  · exact c47_sep_36
  · exact c47_sep_37
  · exact c47_sep_38
  · exact c47_sep_39
  · exact c47_sep_40
  · exact c47_sep_41
  · exact c47_sep_42
  · exact c47_sep_43
  · exact c47_sep_44
  · exact c47_sep_45
  · exact c47_sep_46
theorem c47_sep : ∀ i∈c47I,∀ j∈c47I,i≠j→
    c47P i≠c47P j ∧ c47P i≠c47Q j ∧ c47Q i≠c47P j ∧ c47Q i≠c47Q j := by
  intro i hi j hj hij
  have h : c47PairOK i j=true:=List.all_eq_true.mp (c47_pair_ok i (Finset.mem_range.mp hi)) j (List.mem_range.mpr (Finset.mem_range.mp hj))
  have hh : i=j ∨ (c47P i≠c47P j ∧ c47P i≠c47Q j ∧ c47Q i≠c47P j ∧ c47Q i≠c47Q j) := of_decide_eq_true h
  exact hh.resolve_left hij
theorem c47_prime : ∀ i∈c47I,(c47P i).Prime ∧ (c47Q i).Prime := by
  intro i hi
  have h:i<47:=Finset.mem_range.mp hi
  interval_cases i <;> decide +kernel
theorem c47_contacts : ∀ i∈c47I,
    350≤c47X i ∧ c47X i<1600 ∧ c47P i∣c47X i ∧ c47Q i∣c47X i+1 ∧
    poleBudget (1600/c47P i)<c47P i ∧ poleBudget (1600/c47Q i)<c47Q i := by
  intro i hi
  have h:i<47:=Finset.mem_range.mp hi
  interval_cases i <;> decide +kernel
theorem c47_required (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) : ∀ i∈c47I,
    c47P i∣(gridMass S).den ∨ c47Q i∣(gridMass S).den := by
  intro i hi
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=c47_contacts i hi
  refine grid_contact_prime_factor S 350 1600 (c47P i) (c47Q i)
    (1600/c47P i) (1600/c47Q i) (c47X i)
    (c47_prime i hi).1 (c47_prime i hi).2 le_rfl le_rfl h5 h6 ?_ hg h1 h2 h3 h4
  intro d hd
  have hh:=Finset.mem_Icc.mp (hS hd)
  omega
theorem c47_den_bound (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    (∏ i∈c47I,min (c47P i) (c47Q i))≤(gridMass S).den :=
  disjoint_prime_disjunction_den_bound c47I c47P c47Q _ (gridMass S).den_pos
    c47_prime c47_sep (c47_required S hS hg)
theorem c47_product : (∏ i∈c47I,min (c47P i) (c47Q i))=4517999442147726649447889146325053851664286214442651088775379853481088087738968301884273469229029359800802690620159490788491 := by decide +kernel
theorem c47_numeric (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600) : 4517999442147726649447889146325053851664286214442651088775379853481088087738968301884273469229029359800802690620159490788491≤(gridMass S).den := by
  rw [←c47_product]
  exact c47_den_bound S hS hg
#print axioms c47_numeric
end Erdos287.CompactPole
