import CompactSevenMenus
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem small129_product (L:List ℕ) (h:∀ n∈L,0<n∧n<130)
    (q:ℕ) (hq:q.Prime) (hbig:130≤q) : ¬q∣L.prod := by
  induction L with
  | nil => simp [hq.ne_one]
  | cons n L ih =>
    intro hd
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · have hh:=Nat.le_of_dvd (h n (by simp)).1 hd
      have hlt: n<130:=(h n (by simp)).2
      omega
    · exact ih (fun n hn=>h n (by simp [hn])) hd
theorem no_big129 (n:ℕ) (L:List ℕ) (hL:L.prod=n)
    (h:∀ x∈L,0<x∧x<130) (q:ℕ) (hq:q.Prime) (hbig:130≤q):¬q∣n :=
  hL ▸ small129_product L h q hq hbig

def pool7sites : Finset ℕ := {351,364,370,407,414,425,429,435,475,496,506,532,559,575,638,666,714,736,775,783,799,805,855,868,870,1023,1026,1036,1071,1121,1160,1184,1221,1240,1271,1332,1343,1364}
theorem pool7_eq : pool7=pool7sites := by decide +kernel
theorem pool7_smooth (d:ℕ) (hd:d∈pool7) (q:ℕ) (hq:q.Prime) (hbig:130≤q) :
    ¬q∣d-1 ∧ ¬q∣d ∧ ¬q∣d+1 := by
  rw [pool7_eq] at hd
  simp [pool7sites] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 350 [2, 5, 5, 7] (by decide) (by decide) q hq hbig
    · exact no_big129 351 [3, 3, 3, 13] (by decide) (by decide) q hq hbig
    · exact no_big129 352 [2, 2, 2, 2, 2, 11] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 363 [3, 11, 11] (by decide) (by decide) q hq hbig
    · exact no_big129 364 [2, 2, 7, 13] (by decide) (by decide) q hq hbig
    · exact no_big129 365 [5, 73] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 369 [3, 3, 41] (by decide) (by decide) q hq hbig
    · exact no_big129 370 [2, 5, 37] (by decide) (by decide) q hq hbig
    · exact no_big129 371 [7, 53] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 406 [2, 7, 29] (by decide) (by decide) q hq hbig
    · exact no_big129 407 [11, 37] (by decide) (by decide) q hq hbig
    · exact no_big129 408 [2, 2, 2, 3, 17] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 413 [7, 59] (by decide) (by decide) q hq hbig
    · exact no_big129 414 [2, 3, 3, 23] (by decide) (by decide) q hq hbig
    · exact no_big129 415 [5, 83] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 424 [2, 2, 2, 53] (by decide) (by decide) q hq hbig
    · exact no_big129 425 [5, 5, 17] (by decide) (by decide) q hq hbig
    · exact no_big129 426 [2, 3, 71] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 428 [2, 2, 107] (by decide) (by decide) q hq hbig
    · exact no_big129 429 [3, 11, 13] (by decide) (by decide) q hq hbig
    · exact no_big129 430 [2, 5, 43] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 434 [2, 7, 31] (by decide) (by decide) q hq hbig
    · exact no_big129 435 [3, 5, 29] (by decide) (by decide) q hq hbig
    · exact no_big129 436 [2, 2, 109] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 474 [2, 3, 79] (by decide) (by decide) q hq hbig
    · exact no_big129 475 [5, 5, 19] (by decide) (by decide) q hq hbig
    · exact no_big129 476 [2, 2, 7, 17] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 495 [3, 3, 5, 11] (by decide) (by decide) q hq hbig
    · exact no_big129 496 [2, 2, 2, 2, 31] (by decide) (by decide) q hq hbig
    · exact no_big129 497 [7, 71] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 505 [5, 101] (by decide) (by decide) q hq hbig
    · exact no_big129 506 [2, 11, 23] (by decide) (by decide) q hq hbig
    · exact no_big129 507 [3, 13, 13] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 531 [3, 3, 59] (by decide) (by decide) q hq hbig
    · exact no_big129 532 [2, 2, 7, 19] (by decide) (by decide) q hq hbig
    · exact no_big129 533 [13, 41] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 558 [2, 3, 3, 31] (by decide) (by decide) q hq hbig
    · exact no_big129 559 [13, 43] (by decide) (by decide) q hq hbig
    · exact no_big129 560 [2, 2, 2, 2, 5, 7] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 574 [2, 7, 41] (by decide) (by decide) q hq hbig
    · exact no_big129 575 [5, 5, 23] (by decide) (by decide) q hq hbig
    · exact no_big129 576 [2, 2, 2, 2, 2, 2, 3, 3] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 637 [7, 7, 13] (by decide) (by decide) q hq hbig
    · exact no_big129 638 [2, 11, 29] (by decide) (by decide) q hq hbig
    · exact no_big129 639 [3, 3, 71] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 665 [5, 7, 19] (by decide) (by decide) q hq hbig
    · exact no_big129 666 [2, 3, 3, 37] (by decide) (by decide) q hq hbig
    · exact no_big129 667 [23, 29] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 713 [23, 31] (by decide) (by decide) q hq hbig
    · exact no_big129 714 [2, 3, 7, 17] (by decide) (by decide) q hq hbig
    · exact no_big129 715 [5, 11, 13] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 735 [3, 5, 7, 7] (by decide) (by decide) q hq hbig
    · exact no_big129 736 [2, 2, 2, 2, 2, 23] (by decide) (by decide) q hq hbig
    · exact no_big129 737 [11, 67] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 774 [2, 3, 3, 43] (by decide) (by decide) q hq hbig
    · exact no_big129 775 [5, 5, 31] (by decide) (by decide) q hq hbig
    · exact no_big129 776 [2, 2, 2, 97] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 782 [2, 17, 23] (by decide) (by decide) q hq hbig
    · exact no_big129 783 [3, 3, 3, 29] (by decide) (by decide) q hq hbig
    · exact no_big129 784 [2, 2, 2, 2, 7, 7] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 798 [2, 3, 7, 19] (by decide) (by decide) q hq hbig
    · exact no_big129 799 [17, 47] (by decide) (by decide) q hq hbig
    · exact no_big129 800 [2, 2, 2, 2, 2, 5, 5] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 804 [2, 2, 3, 67] (by decide) (by decide) q hq hbig
    · exact no_big129 805 [5, 7, 23] (by decide) (by decide) q hq hbig
    · exact no_big129 806 [2, 13, 31] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 854 [2, 7, 61] (by decide) (by decide) q hq hbig
    · exact no_big129 855 [3, 3, 5, 19] (by decide) (by decide) q hq hbig
    · exact no_big129 856 [2, 2, 2, 107] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 867 [3, 17, 17] (by decide) (by decide) q hq hbig
    · exact no_big129 868 [2, 2, 7, 31] (by decide) (by decide) q hq hbig
    · exact no_big129 869 [11, 79] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 869 [11, 79] (by decide) (by decide) q hq hbig
    · exact no_big129 870 [2, 3, 5, 29] (by decide) (by decide) q hq hbig
    · exact no_big129 871 [13, 67] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 1022 [2, 7, 73] (by decide) (by decide) q hq hbig
    · exact no_big129 1023 [3, 11, 31] (by decide) (by decide) q hq hbig
    · exact no_big129 1024 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 1025 [5, 5, 41] (by decide) (by decide) q hq hbig
    · exact no_big129 1026 [2, 3, 3, 3, 19] (by decide) (by decide) q hq hbig
    · exact no_big129 1027 [13, 79] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 1035 [3, 3, 5, 23] (by decide) (by decide) q hq hbig
    · exact no_big129 1036 [2, 2, 7, 37] (by decide) (by decide) q hq hbig
    · exact no_big129 1037 [17, 61] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 1070 [2, 5, 107] (by decide) (by decide) q hq hbig
    · exact no_big129 1071 [3, 3, 7, 17] (by decide) (by decide) q hq hbig
    · exact no_big129 1072 [2, 2, 2, 2, 67] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 1120 [2, 2, 2, 2, 2, 5, 7] (by decide) (by decide) q hq hbig
    · exact no_big129 1121 [19, 59] (by decide) (by decide) q hq hbig
    · exact no_big129 1122 [2, 3, 11, 17] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 1159 [19, 61] (by decide) (by decide) q hq hbig
    · exact no_big129 1160 [2, 2, 2, 5, 29] (by decide) (by decide) q hq hbig
    · exact no_big129 1161 [3, 3, 3, 43] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 1183 [7, 13, 13] (by decide) (by decide) q hq hbig
    · exact no_big129 1184 [2, 2, 2, 2, 2, 37] (by decide) (by decide) q hq hbig
    · exact no_big129 1185 [3, 5, 79] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 1220 [2, 2, 5, 61] (by decide) (by decide) q hq hbig
    · exact no_big129 1221 [3, 11, 37] (by decide) (by decide) q hq hbig
    · exact no_big129 1222 [2, 13, 47] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 1239 [3, 7, 59] (by decide) (by decide) q hq hbig
    · exact no_big129 1240 [2, 2, 2, 5, 31] (by decide) (by decide) q hq hbig
    · exact no_big129 1241 [17, 73] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 1270 [2, 5, 127] (by decide) (by decide) q hq hbig
    · exact no_big129 1271 [31, 41] (by decide) (by decide) q hq hbig
    · exact no_big129 1272 [2, 2, 2, 3, 53] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 1331 [11, 11, 11] (by decide) (by decide) q hq hbig
    · exact no_big129 1332 [2, 2, 3, 3, 37] (by decide) (by decide) q hq hbig
    · exact no_big129 1333 [31, 43] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 1342 [2, 11, 61] (by decide) (by decide) q hq hbig
    · exact no_big129 1343 [17, 79] (by decide) (by decide) q hq hbig
    · exact no_big129 1344 [2, 2, 2, 2, 2, 2, 3, 7] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big129 1363 [29, 47] (by decide) (by decide) q hq hbig
    · exact no_big129 1364 [2, 2, 11, 31] (by decide) (by decide) q hq hbig
    · exact no_big129 1365 [3, 5, 7, 13] (by decide) (by decide) q hq hbig

theorem seven_high_weight (d:ℕ) (hd:d∈pool7) (q k:ℕ) (hq:q.Prime)
    (hbig:130≤q) (hqd:q^k∣exampleD): (q:ℤ)^k∣((exampleD/d:ℕ):ℤ) := by
  have hnot:¬q∣d:=(pool7_smooth d hd q hq hbig).2.1
  have hc:Nat.Coprime q d:= hq.coprime_iff_not_dvd.mpr hnot
  have hcp:Nat.Coprime (q^k) d:=hc.pow_left _
  have hi:=pool7_inside d hd
  have hdiv:d∣exampleD:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hi.1.le,hi.2.le⟩)
  have he:exampleD=d*(exampleD/d):=(Nat.mul_div_cancel' hdiv).symm
  rw [he] at hqd
  exact_mod_cast hcp.dvd_of_dvd_mul_left hqd

theorem seven_protected_repair (S:Finset ℕ)
    (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600)
    (hF:∀ d∈Finset.Icc 350 1600\S,∃ q:ℕ,q.Prime∧130≤q∧q∣d)
    (hN:∀ p∈rows7,(p:ℤ)∣∑ d∈S\pool7,((exampleD/d:ℕ):ℤ)) :
    ∃ T⊆pool7,compactGapSafe ((S\pool7)∪T) 350 1600 ∧
      (∀ p∈rows7,(p:ℤ)^2∣∑ d∈(S\pool7)∪T,((exampleD/d:ℕ):ℤ)) ∧
      ∀ q k:ℕ,q.Prime→130≤q→q^k∣exampleD→
        (q:ℤ)^k∣∑ d∈S,((exampleD/d:ℕ):ℤ) →
        (q:ℤ)^k∣∑ d∈(S\pool7)∪T,((exampleD/d:ℕ):ℤ) := by
  have hprot:∀ d∈pool7,d-1∈S∧d+1∈S:=by
    intro d hd
    have hi:=pool7_inside d hd
    constructor
    · by_contra hn
      obtain ⟨q,hq,hbig,hdiv⟩:=hF (d-1) (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),hn⟩)
      exact (pool7_smooth d hd q hq hbig).1 hdiv
    · by_contra hn
      obtain ⟨q,hq,hbig,hdiv⟩:=hF (d+1) (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),hn⟩)
      exact (pool7_smooth d hd q hq hbig).2.2 hdiv
  obtain ⟨T,hT,hgap,hrows⟩:=seven_row_repair S hS hg hprot hN
  refine ⟨T,hT,hgap,hrows,?_⟩
  intro q k hq hbig hqd hsum
  exact replace_preserves_modulus S pool7 T _ _ hT hsum
    (fun d hd=>seven_high_weight d hd q k hq hbig hqd)
#print axioms seven_protected_repair
end Erdos287.FreeLayerLift
