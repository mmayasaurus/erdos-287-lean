import CompactResidueProtection
import CompactFreeGapFixture
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def bigPrimeHoles : Finset ℕ := (Finset.Icc 350 1600).filter
  (fun d=>∃ q∈d.primeFactors,100≤q)
def survivor13 : Finset ℕ := ([351, 364, 377, 494, 533, 559, 611, 624, 637, 650, 689, 741, 780, 949, 988, 1066, 1079, 1105, 1274, 1313, 1456, 1495, 1599] : List ℕ).toFinset
theorem survivor13_count : survivor13.card=23 := by decide +kernel
theorem small_product_no_big (L:List ℕ) (h:∀ n∈L,0<n∧n<100)
    (q:ℕ) (hq:q.Prime) (hbig:100≤q) : ¬q∣L.prod := by
  induction L with
  | nil => simp [hq.ne_one]
  | cons n L ih =>
    intro hd
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · have hh:=Nat.le_of_dvd (h n (by simp)).1 hd
      have hlt: n<100:=(h n (by simp)).2
      omega
    · exact ih (fun n hn=>h n (by simp [hn])) hd

theorem no_big_from_factor (n:ℕ) (L:List ℕ) (hL:L.prod=n)
    (h:∀ x∈L,0<x∧x<100):n∉bigPrimeHoles := by
  intro hn
  obtain ⟨_,q,hq,h100⟩:=Finset.mem_filter.mp hn
  obtain ⟨hq',hd,_⟩:=Nat.mem_primeFactors.mp hq
  exact small_product_no_big L h q hq' h100 (hL.symm ▸ hd)

theorem survivor_351 : 351∈protected13 ∧ 351-1∉bigPrimeHoles ∧ 351+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 350 [2, 5, 5, 7] (by decide) (by decide)
  · exact no_big_from_factor 352 [2, 2, 2, 2, 2, 11] (by decide) (by decide)
theorem survivor_364 : 364∈protected13 ∧ 364-1∉bigPrimeHoles ∧ 364+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 363 [3, 11, 11] (by decide) (by decide)
  · exact no_big_from_factor 365 [5, 73] (by decide) (by decide)
theorem survivor_377 : 377∈protected13 ∧ 377-1∉bigPrimeHoles ∧ 377+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 376 [2, 2, 2, 47] (by decide) (by decide)
  · exact no_big_from_factor 378 [2, 3, 3, 3, 7] (by decide) (by decide)
theorem survivor_494 : 494∈protected13 ∧ 494-1∉bigPrimeHoles ∧ 494+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 493 [17, 29] (by decide) (by decide)
  · exact no_big_from_factor 495 [3, 3, 5, 11] (by decide) (by decide)
theorem survivor_533 : 533∈protected13 ∧ 533-1∉bigPrimeHoles ∧ 533+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 532 [2, 2, 7, 19] (by decide) (by decide)
  · exact no_big_from_factor 534 [2, 3, 89] (by decide) (by decide)
theorem survivor_559 : 559∈protected13 ∧ 559-1∉bigPrimeHoles ∧ 559+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 558 [2, 3, 3, 31] (by decide) (by decide)
  · exact no_big_from_factor 560 [2, 2, 2, 2, 5, 7] (by decide) (by decide)
theorem survivor_611 : 611∈protected13 ∧ 611-1∉bigPrimeHoles ∧ 611+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 610 [2, 5, 61] (by decide) (by decide)
  · exact no_big_from_factor 612 [2, 2, 3, 3, 17] (by decide) (by decide)
theorem survivor_624 : 624∈protected13 ∧ 624-1∉bigPrimeHoles ∧ 624+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 623 [7, 89] (by decide) (by decide)
  · exact no_big_from_factor 625 [5, 5, 5, 5] (by decide) (by decide)
theorem survivor_637 : 637∈protected13 ∧ 637-1∉bigPrimeHoles ∧ 637+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 636 [2, 2, 3, 53] (by decide) (by decide)
  · exact no_big_from_factor 638 [2, 11, 29] (by decide) (by decide)
theorem survivor_650 : 650∈protected13 ∧ 650-1∉bigPrimeHoles ∧ 650+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 649 [11, 59] (by decide) (by decide)
  · exact no_big_from_factor 651 [3, 7, 31] (by decide) (by decide)
theorem survivor_689 : 689∈protected13 ∧ 689-1∉bigPrimeHoles ∧ 689+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 688 [2, 2, 2, 2, 43] (by decide) (by decide)
  · exact no_big_from_factor 690 [2, 3, 5, 23] (by decide) (by decide)
theorem survivor_741 : 741∈protected13 ∧ 741-1∉bigPrimeHoles ∧ 741+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 740 [2, 2, 5, 37] (by decide) (by decide)
  · exact no_big_from_factor 742 [2, 7, 53] (by decide) (by decide)
theorem survivor_780 : 780∈protected13 ∧ 780-1∉bigPrimeHoles ∧ 780+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 779 [19, 41] (by decide) (by decide)
  · exact no_big_from_factor 781 [11, 71] (by decide) (by decide)
theorem survivor_949 : 949∈protected13 ∧ 949-1∉bigPrimeHoles ∧ 949+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 948 [2, 2, 3, 79] (by decide) (by decide)
  · exact no_big_from_factor 950 [2, 5, 5, 19] (by decide) (by decide)
theorem survivor_988 : 988∈protected13 ∧ 988-1∉bigPrimeHoles ∧ 988+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 987 [3, 7, 47] (by decide) (by decide)
  · exact no_big_from_factor 989 [23, 43] (by decide) (by decide)
theorem survivor_1066 : 1066∈protected13 ∧ 1066-1∉bigPrimeHoles ∧ 1066+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 1065 [3, 5, 71] (by decide) (by decide)
  · exact no_big_from_factor 1067 [11, 97] (by decide) (by decide)
theorem survivor_1079 : 1079∈protected13 ∧ 1079-1∉bigPrimeHoles ∧ 1079+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 1078 [2, 7, 7, 11] (by decide) (by decide)
  · exact no_big_from_factor 1080 [2, 2, 2, 3, 3, 3, 5] (by decide) (by decide)
theorem survivor_1105 : 1105∈protected13 ∧ 1105-1∉bigPrimeHoles ∧ 1105+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 1104 [2, 2, 2, 2, 3, 23] (by decide) (by decide)
  · exact no_big_from_factor 1106 [2, 7, 79] (by decide) (by decide)
theorem survivor_1274 : 1274∈protected13 ∧ 1274-1∉bigPrimeHoles ∧ 1274+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 1273 [19, 67] (by decide) (by decide)
  · exact no_big_from_factor 1275 [3, 5, 5, 17] (by decide) (by decide)
theorem survivor_1313 : 1313∈protected13 ∧ 1313-1∉bigPrimeHoles ∧ 1313+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 1312 [2, 2, 2, 2, 2, 41] (by decide) (by decide)
  · exact no_big_from_factor 1314 [2, 3, 3, 73] (by decide) (by decide)
theorem survivor_1456 : 1456∈protected13 ∧ 1456-1∉bigPrimeHoles ∧ 1456+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 1455 [3, 5, 97] (by decide) (by decide)
  · exact no_big_from_factor 1457 [31, 47] (by decide) (by decide)
theorem survivor_1495 : 1495∈protected13 ∧ 1495-1∉bigPrimeHoles ∧ 1495+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 1494 [2, 3, 3, 83] (by decide) (by decide)
  · exact no_big_from_factor 1496 [2, 2, 2, 11, 17] (by decide) (by decide)
theorem survivor_1599 : 1599∈protected13 ∧ 1599-1∉bigPrimeHoles ∧ 1599+1∉bigPrimeHoles := by
  refine ⟨by decide +kernel,?_,?_⟩
  · exact no_big_from_factor 1598 [2, 17, 47] (by decide) (by decide)
  · exact no_big_from_factor 1600 [2, 2, 2, 2, 2, 2, 5, 5] (by decide) (by decide)
theorem survivor13_members (n:ℕ) (hn:n∈survivor13) :
    n∈protected13 ∧ n-1∉bigPrimeHoles ∧ n+1∉bigPrimeHoles := by
  simp [survivor13] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact survivor_351
  · exact survivor_364
  · exact survivor_377
  · exact survivor_494
  · exact survivor_533
  · exact survivor_559
  · exact survivor_611
  · exact survivor_624
  · exact survivor_637
  · exact survivor_650
  · exact survivor_689
  · exact survivor_741
  · exact survivor_780
  · exact survivor_949
  · exact survivor_988
  · exact survivor_1066
  · exact survivor_1079
  · exact survivor_1105
  · exact survivor_1274
  · exact survivor_1313
  · exact survivor_1456
  · exact survivor_1495
  · exact survivor_1599
theorem bigPrime_protected_lower (F:Finset ℕ) (hF:F⊆bigPrimeHoles) :
    23≤(protected13.filter (fun n=>n-1∉F∧n+1∉F)).card := by
  rw [←survivor13_count]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hP,h1,h2⟩:=survivor13_members n hn
  exact Finset.mem_filter.mpr ⟨hP,fun h=>h1 (hF h),fun h=>h2 (hF h)⟩
#print axioms bigPrime_protected_lower

/-- If every omitted site has a large prime factor, the 23
surviving neighbor-protected sites allow correction of the whole
13² condition whenever the top-digit condition already holds. -/
theorem bigPrime_gap_lift (S:Finset ℕ)
    (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600)
    (hF:Finset.Icc 350 1600\S⊆bigPrimeHoles)
    (hN:(13:ℤ)∣∑ d∈S\survivor13,((exampleD/d:ℕ):ℤ)):
    ∃ T⊆survivor13,compactGapSafe ((S\survivor13)∪T) 350 1600 ∧
      (13:ℤ)^2∣∑ d∈(S\survivor13)∪T,((exampleD/d:ℕ):ℤ) := by
  let F:=protected13\survivor13
  have hsub:survivor13⊆protected13:=fun n hn=>(survivor13_members n hn).1
  have hpool:protected13\F=survivor13:=by
    ext n
    simp [F]
    tauto
  have hcard:F.card≤78:=by
    have he:=Finset.card_sdiff_of_subset hsub
    rw [protected13_count,survivor13_count] at he
    change (protected13\survivor13).card≤78
    omega
  have hprot:∀ d∈protected13\F,d-1∈S∧d+1∈S:=by
    rw [hpool]
    intro d hd
    obtain ⟨hP,h1,h2⟩:=survivor13_members d hd
    have hi:350<d∧d<1600:=(Finset.mem_filter.mp hP).2
    constructor
    · by_contra hn
      exact h1 (hF (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),hn⟩))
    · by_contra hn
      exact h2 (hF (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),hn⟩))
  have hh:=protected13_gap_lift S F hS hg hcard hprot (by rwa [hpool])
  simpa only [hpool] using hh
#print axioms bigPrime_gap_lift
end Erdos287.FreeLayerLift
