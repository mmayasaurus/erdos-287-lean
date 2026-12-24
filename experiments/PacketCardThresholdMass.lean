module
public import PacketFiveCardStrong
public import GapRangeSecant
@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Erdos287
/-- Truncate the weight function at t. Then counting provides the
constant part of mass and full-interval domination bounds the excess.
This avoids enumerating subsets of the same cardinality. -/
theorem count_mass_threshold (xs U : List Nat) (w : Nat→Rat) (t : Rat) (K : Nat)
    (hn : xs.Nodup) (hsub : ∀ d∈xs,d∈U) (hk : xs.length≤K) (ht : 0≤t) :
    (xs.map w).sum ≤ (K:Rat)*t+(U.map (fun d=>max 0 (w d-t))).sum := by
  have hdom := rat_weighted_domination (fun d=>max 0 (w d-t)) xs U hn hsub (fun d=>le_max_left _ _)
  have hsplit : ∀ L : List Nat, (L.map w).sum≤(L.length:Rat)*t+(L.map (fun d=>max 0 (w d-t))).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha : w a≤t+max 0 (w a-t) := by
        have h := le_max_right 0 (w a-t)
        linarith
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
  have hc : (xs.length:Rat)*t≤(K:Rat)*t :=
     mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ht
  linarith [hsplit xs]
def fiveAvailable : List Nat := (List.range' 196 392).filter
  (fun d=>decide (d∉[201,219,236,249,269,284,292,331,353,365,402,413,426,498,512,531,538,568]))

theorem five_available_of_unit_sum (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587) :
    ∀ d∈xs,d∈fiveAvailable := by
  have hp59 := row59_five_pattern xs hg hpos he hlo hhi
  have hp67 := row67_five_pattern xs hg hpos he hlo hhi
  have hp71 := row71_five_pattern xs hg hpos he hlo hhi
  have hp73 := row73_five_pattern xs hg hpos he hlo hhi
  have hp83 := row83_five_pattern xs hg hpos he hlo hhi
  have hz236 : 236∉xs := pattern_family_omission xs 59 4 [[],[5, 6, 8]] (by decide) hp59 (by decide +kernel)
  have hz413 : 413∉xs := pattern_family_omission xs 59 7 [[],[5, 6, 8]] (by decide) hp59 (by decide +kernel)
  have hz531 : 531∉xs := pattern_family_omission xs 59 9 [[],[5, 6, 8]] (by decide) hp59 (by decide +kernel)
  have hz201 : 201∉xs := pattern_family_omission xs 67 3 [[],[4, 5, 7, 8]] (by decide) hp67 (by decide +kernel)
  have hz402 : 402∉xs := pattern_family_omission xs 67 6 [[],[4, 5, 7, 8]] (by decide) hp67 (by decide +kernel)
  have hz284 : 284∉xs := pattern_family_omission xs 71 4 [[],[3, 5, 7]] (by decide) hp71 (by decide +kernel)
  have hz426 : 426∉xs := pattern_family_omission xs 71 6 [[],[3, 5, 7]] (by decide) hp71 (by decide +kernel)
  have hz568 : 568∉xs := pattern_family_omission xs 71 8 [[],[3, 5, 7]] (by decide) hp71 (by decide +kernel)
  have hz219 : 219∉xs := pattern_family_omission xs 73 3 [[],[6, 7, 8]] (by decide) hp73 (by decide +kernel)
  have hz292 : 292∉xs := pattern_family_omission xs 73 4 [[],[6, 7, 8]] (by decide) hp73 (by decide +kernel)
  have hz365 : 365∉xs := pattern_family_omission xs 73 5 [[],[6, 7, 8]] (by decide) hp73 (by decide +kernel)
  have hz249 : 249∉xs := pattern_family_omission xs 83 3 [[],[4, 5, 7]] (by decide) hp83 (by decide +kernel)
  have hz498 : 498∉xs := pattern_family_omission xs 83 6 [[],[4, 5, 7]] (by decide) hp83 (by decide +kernel)
  have ha269 := absent_of_bounded_multiples 269 0 2 2 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 269)).mp hr with h|h <;> omega)
    (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have hz269 : 269∉xs := fun h=>ha269 _ h (by decide)
  have hz538 : 538∉xs := fun h=>ha269 _ h (by decide)
  have ha331 := absent_of_bounded_multiples 331 0 1 1 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 331)).mp hr with h|h <;> omega)
    (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have hz331 : 331∉xs := fun h=>ha331 _ h (by decide)
  have ha353 := absent_of_bounded_multiples 353 0 1 1 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 353)).mp hr with h|h <;> omega)
    (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have hz353 : 353∉xs := fun h=>ha353 _ h (by decide)
  have ha2 := absent_of_bounded_multiples 2 8 1 1 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hr with h|h <;> omega)
    (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have hz512 : 512∉xs := fun h=>ha2 _ h (by decide)
  have hN : ∀ d∈xs,d∈fiveAvailable := by
    intro d hd
    have h1 := hlo d hd
    have h2 := hhi d hd
    apply List.mem_filter.mpr
    refine ⟨List.mem_range'_1.mpr (by omega),?_⟩
    apply decide_eq_true
    intro hh
    simp at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
  exact hN

theorem five_mass_count_lower (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587)
    (hl : 196∈xs) (hr : 587∈xs) : 348≤xs.length := by
  have hN := five_available_of_unit_sum xs hg hpos he hlo hhi
  by_contra h
  have hc := count_mass_threshold xs fiveAvailable (fun d=>(1:Rat)/d) ((1:Rat)/559) 347
    (smallGaps_nodup _ hg) hN (by omega) (by decide +kernel)
  have hm : (347:Rat)*(1/559)+(fiveAvailable.map (fun d=>max 0 ((1:Rat)/d-1/559))).sum<1 := by decide +kernel
  have hs := (unitSum_one_iff xs hpos).mpr he
  change unitSum xs≤_ at hc
  rw [hs] at hc
  exact (not_lt_of_ge hc) hm
#print axioms count_mass_threshold
#print axioms five_mass_count_lower
end Erdos287

namespace Erdos287
theorem count_mass_lower_threshold (xs U : List Nat) (w : Nat→Rat) (t : Rat) (K : Nat)
    (hn : xs.Nodup) (hsub : ∀ d∈xs,d∈U) (hk : K≤xs.length) (ht : 0≤t) :
    (K:Rat)*t-(U.map (fun d=>max 0 (t-w d))).sum ≤ (xs.map w).sum := by
  have hdom := rat_weighted_domination (fun d=>max 0 (t-w d)) xs U hn hsub (fun d=>le_max_left _ _)
  have hsplit : ∀ L : List Nat, (L.length:Rat)*t-(L.map (fun d=>max 0 (t-w d))).sum≤(L.map w).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha : t-max 0 (t-w a)≤w a := by
        have h := le_max_right 0 (t-w a)
        linarith
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
  have hc : (K:Rat)*t≤(xs.length:Rat)*t :=
     mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ht
  linarith [hsplit xs]
#print axioms count_mass_lower_threshold
end Erdos287

namespace Erdos287
theorem five_mass_count_upper (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587) : xs.length≤364 := by
  have hN := five_available_of_unit_sum xs hg hpos he hlo hhi
  by_contra h
  have hc := count_mass_lower_threshold xs fiveAvailable (fun d=>(1:Rat)/d) ((1:Rat)/206) 365
    (smallGaps_nodup _ hg) hN (by omega) (by decide +kernel)
  have hm : 1<(365:Rat)*(1/206)-(fiveAvailable.map (fun d=>max 0 (1/206-(1:Rat)/d))).sum := by decide +kernel
  have hs := (unitSum_one_iff xs hpos).mpr he
  change _≤unitSum xs at hc
  rw [hs] at hc
  exact (not_lt_of_ge hc) hm
#print axioms five_available_of_unit_sum
#print axioms five_mass_count_upper
end Erdos287

namespace Erdos287
theorem five_mass_count_interval (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587)
    (hl : 196∈xs) (hr : 587∈xs) :
    348≤xs.length ∧ xs.length≤364 :=
  ⟨five_mass_count_lower xs hg hpos he hlo hhi hl hr,
   five_mass_count_upper xs hg hpos he hlo hhi⟩
#print axioms five_mass_count_interval
end Erdos287
