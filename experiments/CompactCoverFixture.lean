import CompactCoverProduct
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cvV (i:ℕ) : Finset ℕ := ((([[239, 269, 337, 359, 449, 479, 673, 719, 1433, 1439], [293, 367, 439, 587, 659, 733, 877, 1171, 1319], [233, 311, 349, 389, 467, 523, 701, 1399], [307, 409, 461, 613, 691, 1229, 1381], [281, 421, 563, 631, 1123], [229, 457, 1373], [271, 541, 677], [331, 661, 1321], [379, 569, 757], [431, 647, 863], [347, 463, 521], [263, 1051, 1579], [401, 601, 1201], [257, 643, 1543], [251, 503], [419, 839], [443, 887], [491, 983], [499, 997], [509, 1019], [547, 1093], [277, 1109], [577, 1153], [593, 1187], [607, 1213], [619, 1237], [641, 1283], [653, 1307], [683, 1367], [241, 1447], [727, 1453], [743, 1487], [373, 1493], [761, 1523], [383, 1531]]) : List (List ℕ))[i]?.getD []).toFinset
def cvE (i:ℕ) : List (ℕ × ℕ × ℕ) := (([[(239,359,717), (239,479,478), (1433,239,1433), (269,359,1076), (269,673,1345), (449,337,1347), (673,337,673), (359,479,1436), (359,719,718), (673,449,1346), (479,719,1437), (719,1439,1438)], [(439,293,878), (293,587,586), (293,733,1465), (1171,293,1171), (733,367,733), (439,659,1317), (877,439,877), (659,1319,1318)], [(233,311,932), (349,233,698), (233,467,466), (233,1399,1398), (311,389,1555), (311,467,933), (523,349,1046), (467,701,1401)], [(409,307,1227), (307,461,921), (613,307,613), (307,1229,1228), (613,409,1226), (691,461,1382), (1381,691,1381)], [(421,281,842), (281,563,562), (1123,281,1123), (631,421,1262)], [(457,229,457), (1373,229,1373)], [(541,271,541), (677,271,1354)], [(661,331,661), (1321,661,1321)], [(379,569,1137), (757,379,757)], [(431,647,1293), (431,863,862)], [(347,463,1388), (347,521,1041)], [(1051,263,1051), (263,1579,1578)], [(601,401,1202), (1201,601,1201)], [(257,643,1285), (257,1543,1542)], [(251,503,502)], [(419,839,838)], [(443,887,886)], [(491,983,982)], [(997,499,997)], [(509,1019,1018)], [(1093,547,1093)], [(277,1109,1108)], [(1153,577,1153)], [(593,1187,1186)], [(1213,607,1213)], [(1237,619,1237)], [(641,1283,1282)], [(653,1307,1306)], [(683,1367,1366)], [(241,1447,1446)], [(1453,727,1453)], [(743,1487,1486)], [(373,1493,1492)], [(761,1523,1522)], [(1531,383,1531)]]) : List (List (ℕ × ℕ × ℕ)))[i]?.getD []
def cvB (i:ℕ) : ℕ := (([13991562120119, 31108825831, 11810237129, 86764033, 118301, 229, 271, 661, 379, 431, 347, 263, 601, 257, 251, 419, 443, 491, 499, 509, 547, 277, 577, 593, 607, 619, 641, 653, 683, 241, 727, 743, 373, 761, 383]) : List ℕ)[i]?.getD 0
def cvI : Finset ℕ := Finset.range 35
def cvPairs (i:ℕ) : List (ℕ×ℕ) := (cvE i).map fun e=> (e.1,e.2.1)
def cvOK (i:ℕ) (C:Finset ℕ) : Bool := decide ((∀ e∈cvPairs i,e.1∈C ∨ e.2∈C) → cvB i≤∏ p∈C,p)
theorem cvRows (i:ℕ) (hi:i∈cvI) : ∀ e∈cvE i, e.1.Prime ∧ e.2.1.Prime ∧ e.1∈cvV i ∧ e.2.1∈cvV i ∧ 350≤e.2.2 ∧ e.2.2<1600 ∧ e.1∣e.2.2 ∧ e.2.1∣e.2.2+1 ∧ poleBudget (1600/e.1)<e.1 ∧ poleBudget (1600/e.2.1)<e.2.1 := by
  have h:i<35:=Finset.mem_range.mp hi
  interval_cases i <;> decide +kernel
theorem cvPrime (i:ℕ) (hi:i∈cvI) : ∀ p∈cvV i,p.Prime := by
  have h:i<35:=Finset.mem_range.mp hi
  interval_cases i <;> decide +kernel
def cvSep (i j:ℕ) : Bool := decide (i=j ∨ Disjoint (cvV i) (cvV j))
theorem cvSep0 : (List.range 35).all (cvSep 0)=true := by decide +kernel
theorem cvSep1 : (List.range 35).all (cvSep 1)=true := by decide +kernel
theorem cvSep2 : (List.range 35).all (cvSep 2)=true := by decide +kernel
theorem cvSep3 : (List.range 35).all (cvSep 3)=true := by decide +kernel
theorem cvSep4 : (List.range 35).all (cvSep 4)=true := by decide +kernel
theorem cvSep5 : (List.range 35).all (cvSep 5)=true := by decide +kernel
theorem cvSep6 : (List.range 35).all (cvSep 6)=true := by decide +kernel
theorem cvSep7 : (List.range 35).all (cvSep 7)=true := by decide +kernel
theorem cvSep8 : (List.range 35).all (cvSep 8)=true := by decide +kernel
theorem cvSep9 : (List.range 35).all (cvSep 9)=true := by decide +kernel
theorem cvSep10 : (List.range 35).all (cvSep 10)=true := by decide +kernel
theorem cvSep11 : (List.range 35).all (cvSep 11)=true := by decide +kernel
theorem cvSep12 : (List.range 35).all (cvSep 12)=true := by decide +kernel
theorem cvSep13 : (List.range 35).all (cvSep 13)=true := by decide +kernel
theorem cvSep14 : (List.range 35).all (cvSep 14)=true := by decide +kernel
theorem cvSep15 : (List.range 35).all (cvSep 15)=true := by decide +kernel
theorem cvSep16 : (List.range 35).all (cvSep 16)=true := by decide +kernel
theorem cvSep17 : (List.range 35).all (cvSep 17)=true := by decide +kernel
theorem cvSep18 : (List.range 35).all (cvSep 18)=true := by decide +kernel
theorem cvSep19 : (List.range 35).all (cvSep 19)=true := by decide +kernel
theorem cvSep20 : (List.range 35).all (cvSep 20)=true := by decide +kernel
theorem cvSep21 : (List.range 35).all (cvSep 21)=true := by decide +kernel
theorem cvSep22 : (List.range 35).all (cvSep 22)=true := by decide +kernel
theorem cvSep23 : (List.range 35).all (cvSep 23)=true := by decide +kernel
theorem cvSep24 : (List.range 35).all (cvSep 24)=true := by decide +kernel
theorem cvSep25 : (List.range 35).all (cvSep 25)=true := by decide +kernel
theorem cvSep26 : (List.range 35).all (cvSep 26)=true := by decide +kernel
theorem cvSep27 : (List.range 35).all (cvSep 27)=true := by decide +kernel
theorem cvSep28 : (List.range 35).all (cvSep 28)=true := by decide +kernel
theorem cvSep29 : (List.range 35).all (cvSep 29)=true := by decide +kernel
theorem cvSep30 : (List.range 35).all (cvSep 30)=true := by decide +kernel
theorem cvSep31 : (List.range 35).all (cvSep 31)=true := by decide +kernel
theorem cvSep32 : (List.range 35).all (cvSep 32)=true := by decide +kernel
theorem cvSep33 : (List.range 35).all (cvSep 33)=true := by decide +kernel
theorem cvSep34 : (List.range 35).all (cvSep 34)=true := by decide +kernel
theorem cvSepRow (i:ℕ) (h:i<35) : (List.range 35).all (cvSep i)=true := by
  interval_cases i
  · exact cvSep0
  · exact cvSep1
  · exact cvSep2
  · exact cvSep3
  · exact cvSep4
  · exact cvSep5
  · exact cvSep6
  · exact cvSep7
  · exact cvSep8
  · exact cvSep9
  · exact cvSep10
  · exact cvSep11
  · exact cvSep12
  · exact cvSep13
  · exact cvSep14
  · exact cvSep15
  · exact cvSep16
  · exact cvSep17
  · exact cvSep18
  · exact cvSep19
  · exact cvSep20
  · exact cvSep21
  · exact cvSep22
  · exact cvSep23
  · exact cvSep24
  · exact cvSep25
  · exact cvSep26
  · exact cvSep27
  · exact cvSep28
  · exact cvSep29
  · exact cvSep30
  · exact cvSep31
  · exact cvSep32
  · exact cvSep33
  · exact cvSep34
theorem cvDisjoint : (↑cvI:Set ℕ).PairwiseDisjoint cvV := by
  intro i hi j hj hij
  have h := List.all_eq_true.mp (cvSepRow i (Finset.mem_range.mp hi)) j (List.mem_range.mpr (Finset.mem_range.mp hj))
  have hh : i=j ∨ Disjoint (cvV i) (cvV j):=of_decide_eq_true h
  exact hh.resolve_left hij
theorem cvBound0 : ∀ C∈(cvV 0).powerset, cvOK 0 C=true := by decide +kernel
theorem cvBound1 : ∀ C∈(cvV 1).powerset, cvOK 1 C=true := by decide +kernel
theorem cvBound2 : ∀ C∈(cvV 2).powerset, cvOK 2 C=true := by decide +kernel
theorem cvBound3 : ∀ C∈(cvV 3).powerset, cvOK 3 C=true := by decide +kernel
theorem cvBound4 : ∀ C∈(cvV 4).powerset, cvOK 4 C=true := by decide +kernel
theorem cvBound5 : ∀ C∈(cvV 5).powerset, cvOK 5 C=true := by decide +kernel
theorem cvBound6 : ∀ C∈(cvV 6).powerset, cvOK 6 C=true := by decide +kernel
theorem cvBound7 : ∀ C∈(cvV 7).powerset, cvOK 7 C=true := by decide +kernel
theorem cvBound8 : ∀ C∈(cvV 8).powerset, cvOK 8 C=true := by decide +kernel
theorem cvBound9 : ∀ C∈(cvV 9).powerset, cvOK 9 C=true := by decide +kernel
theorem cvBound10 : ∀ C∈(cvV 10).powerset, cvOK 10 C=true := by decide +kernel
theorem cvBound11 : ∀ C∈(cvV 11).powerset, cvOK 11 C=true := by decide +kernel
theorem cvBound12 : ∀ C∈(cvV 12).powerset, cvOK 12 C=true := by decide +kernel
theorem cvBound13 : ∀ C∈(cvV 13).powerset, cvOK 13 C=true := by decide +kernel
theorem cvBound14 : ∀ C∈(cvV 14).powerset, cvOK 14 C=true := by decide +kernel
theorem cvBound15 : ∀ C∈(cvV 15).powerset, cvOK 15 C=true := by decide +kernel
theorem cvBound16 : ∀ C∈(cvV 16).powerset, cvOK 16 C=true := by decide +kernel
theorem cvBound17 : ∀ C∈(cvV 17).powerset, cvOK 17 C=true := by decide +kernel
theorem cvBound18 : ∀ C∈(cvV 18).powerset, cvOK 18 C=true := by decide +kernel
theorem cvBound19 : ∀ C∈(cvV 19).powerset, cvOK 19 C=true := by decide +kernel
theorem cvBound20 : ∀ C∈(cvV 20).powerset, cvOK 20 C=true := by decide +kernel
theorem cvBound21 : ∀ C∈(cvV 21).powerset, cvOK 21 C=true := by decide +kernel
theorem cvBound22 : ∀ C∈(cvV 22).powerset, cvOK 22 C=true := by decide +kernel
theorem cvBound23 : ∀ C∈(cvV 23).powerset, cvOK 23 C=true := by decide +kernel
theorem cvBound24 : ∀ C∈(cvV 24).powerset, cvOK 24 C=true := by decide +kernel
theorem cvBound25 : ∀ C∈(cvV 25).powerset, cvOK 25 C=true := by decide +kernel
theorem cvBound26 : ∀ C∈(cvV 26).powerset, cvOK 26 C=true := by decide +kernel
theorem cvBound27 : ∀ C∈(cvV 27).powerset, cvOK 27 C=true := by decide +kernel
theorem cvBound28 : ∀ C∈(cvV 28).powerset, cvOK 28 C=true := by decide +kernel
theorem cvBound29 : ∀ C∈(cvV 29).powerset, cvOK 29 C=true := by decide +kernel
theorem cvBound30 : ∀ C∈(cvV 30).powerset, cvOK 30 C=true := by decide +kernel
theorem cvBound31 : ∀ C∈(cvV 31).powerset, cvOK 31 C=true := by decide +kernel
theorem cvBound32 : ∀ C∈(cvV 32).powerset, cvOK 32 C=true := by decide +kernel
theorem cvBound33 : ∀ C∈(cvV 33).powerset, cvOK 33 C=true := by decide +kernel
theorem cvBound34 : ∀ C∈(cvV 34).powerset, cvOK 34 C=true := by decide +kernel
theorem cvBound (i:ℕ) (h:i<35) : ∀ C∈(cvV i).powerset, cvOK i C=true := by
  interval_cases i
  · exact cvBound0
  · exact cvBound1
  · exact cvBound2
  · exact cvBound3
  · exact cvBound4
  · exact cvBound5
  · exact cvBound6
  · exact cvBound7
  · exact cvBound8
  · exact cvBound9
  · exact cvBound10
  · exact cvBound11
  · exact cvBound12
  · exact cvBound13
  · exact cvBound14
  · exact cvBound15
  · exact cvBound16
  · exact cvBound17
  · exact cvBound18
  · exact cvBound19
  · exact cvBound20
  · exact cvBound21
  · exact cvBound22
  · exact cvBound23
  · exact cvBound24
  · exact cvBound25
  · exact cvBound26
  · exact cvBound27
  · exact cvBound28
  · exact cvBound29
  · exact cvBound30
  · exact cvBound31
  · exact cvBound32
  · exact cvBound33
  · exact cvBound34
theorem cvRequired (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600) (i:ℕ) (hi:i∈cvI) : ∀ e∈cvPairs i,e.1∣(gridMass S).den ∨ e.2∣(gridMass S).den := by
  intro e he
  obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he
  obtain ⟨hp,hq,_,_,h1,h2,h3,h4,h5,h6⟩:=cvRows i hi f hf
  refine grid_contact_prime_factor S 350 1600 f.1 f.2.1 (1600/f.1) (1600/f.2.1) f.2.2 hp hq le_rfl le_rfl h5 h6 ?_ hg h1 h2 h3 h4
  intro d hd
  have hh:=Finset.mem_Icc.mp (hS hd)
  omega
theorem cvCombined (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600) : (∏ i∈cvI,cvB i)≤(gridMass S).den := by
  apply grouped_contact_bound cvI cvV cvB _ (gridMass S).den_pos cvPrime cvDisjoint
  intro i hi
  let D:=(gridMass S).den
  let C:=(cvV i).filter (fun p=>p∣D)
  have hC:C∈(cvV i).powerset:=Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hcheck:=cvBound i (Finset.mem_range.mp hi) C hC
  have hh:(∀ e∈cvPairs i,e.1∈C ∨ e.2∈C) → cvB i≤∏ p∈C,p:=of_decide_eq_true hcheck
  apply hh
  intro e he
  obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he
  obtain ⟨_,_,hp,hq,_,_,_,_,_,_⟩:=cvRows i hi f hf
  rcases cvRequired S hS hg i hi (f.1,f.2.1) (List.mem_map.mpr ⟨f,hf,rfl⟩) with hd|hd
  · exact Or.inl (Finset.mem_filter.mpr ⟨hp,hd⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hq,hd⟩)
theorem cvNumeric (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600) : 2282153210419925505170224290146255097129870329001798907762460860020855811552974943954688434509160551964770269566465017083119259≤(gridMass S).den := by
  have h:(∏ i∈cvI,cvB i)=2282153210419925505170224290146255097129870329001798907762460860020855811552974943954688434509160551964770269566465017083119259:=by decide +kernel
  rw [← h]
  exact cvCombined S hS hg
#print axioms cvNumeric
end Erdos287.CompactPole
