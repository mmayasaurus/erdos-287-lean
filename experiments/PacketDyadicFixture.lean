module
public import PacketDyadicGrid
public import UniformPatternOmission
public import RestrictedCofactors
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- The row with prime 197 forces 2561 to be absent. Its adjacent
smooth site 2560 must appear, yet the top dyadic level prohibits it. -/
theorem packet197_dyadic_conflict (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1595≤d) (hhi : ∀ d∈xs,d≤3350)
    (hl : ∃ d∈xs,d≤2560) (hr : ∃ d∈xs,2561≤d) : False := by
  -- The actual quotient lower bound follows from divisibility, so
  -- the ambient lower bound need not be as large as nine times 197.
  have hH : 0<197^1 := by decide
  have hsub : (quotientRow xs 197).Sublist (List.range' 9 9) := by
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · apply List.subperm_of_subset (quotientRow_ordered xs 197 (by decide) hg).nodup
      intro c hc
      have hd := (quotientRow_mem xs 197 c (by decide)).mp hc
      have h1 := hlo _ hd
      have h2 := hhi _ hd
      exact List.mem_range'_1.mpr (by omega)
    · exact (quotientRow_ordered xs 197 (by decide) hg).imp (fun h=>Nat.le_of_lt h)
    · exact List.pairwise_le_range' _
  have hc := top_layer_congruence 197 0 12252240 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 197)).mp hr with h|h <;> omega)
    hpos he (by
      intro d hd hv
      have hweight : ∀ c∈List.range' 9 9,c∣12252240 := by decide +kernel
      apply hweight
      apply hsub.subset
      exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩)
  have hm : ((quotientRow xs 197).map (fun c=>12252240/c)).sum%197=0 := by
    apply Nat.mod_eq_zero_of_dvd
    simpa [quotientRow,Function.comp_def] using hc
  have cert : ∀ ks∈choices (List.range' 9 9),
      (ks.map (fun c=>12252240/c)).sum%197=0 → ks∈[[],[9,10,16]] := by decide +kernel
  have hp := cert _ (mem_choices_of_sublist hsub) hm
  have h2561 : 2561∉xs := by
    apply pattern_family_omission xs 197 13 [[],[9,10,16]] (by decide) hp (by decide +kernel)
  -- Exclude 2048 by its unique top power of two. Then the level 512
  -- has remaining cofactors 5 and 6; 6 is ruled out at level 1024.
  have habs2048 := absent_of_bounded_multiples 2 10 1 1 xs (by decide)
    (by intro r hr h1 h2; omega) (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have h2048 : 2048∉xs := fun h=>habs2048 2048 h (by decide)
  have habs3072 := absent_with_cofactor_cover 2 9 3 xs [3] (by decide)
    (by intro r hr h1 h2; omega) (smallGaps_nodup _ hg) hpos he
    (by intro d hd hv
        have h1 := hlo d hd
        have h2 := hhi d hd
        obtain ⟨c,hc⟩ := hv
        norm_num at hc
        have hneq : c≠2 := by intro eq; apply h2048; simpa [hc,eq] using hd
        have heq : c=3 := by omega
        simp [hc,heq])
    (by decide) (by decide)
  have h3072 : 3072∉xs := fun h=>habs3072 3072 h (by decide)
  have habs2560 := absent_with_cofactor_cover 2 8 5 xs [5] (by decide)
    (by intro r hr h1 h2; omega) (smallGaps_nodup _ hg) hpos he
    (by intro d hd hv
        have h1 := hlo d hd
        have h2 := hhi d hd
        obtain ⟨c,hc⟩ := hv
        norm_num at hc
        have hneq4 : c≠4 := by intro eq; apply h2048; simpa [hc,eq] using hd
        have hneq6 : c≠6 := by intro eq; apply h3072; simpa [hc,eq] using hd
        have heq : c=5 := by omega
        simp [hc,heq])
    (by decide) (by decide)
  exact (interior_pair_present xs 2560 hg hl hr).elim
    (fun h=>habs2560 2560 h (by decide)) h2561
#print axioms packet197_dyadic_conflict
end Erdos287

namespace Erdos287
/-- A dyadically forbidden site can force an entire nonzero packet,
not just one neighbor. This applies to the 73-row instance. -/
theorem packet73_dyadic_forced (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587)
    (hl : ∃ d∈xs,d≤511) (hr : ∃ d∈xs,512≤d) :
    438∈xs ∧ 511∈xs ∧ 584∈xs := by
  have habs512 := absent_of_bounded_multiples 2 8 1 1 xs (by decide)
    (by intro r hr h1 h2; omega) (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have h512 : 512∉xs := fun h=>habs512 512 h (by decide)
  have h511 := (interior_pair_present xs 511 hg hl hr).resolve_right h512
  have hsub : (quotientRow xs 73).Sublist (List.range' 3 6) := by
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · apply List.subperm_of_subset (quotientRow_ordered xs 73 (by decide) hg).nodup
      intro c hc
      have hd := (quotientRow_mem xs 73 c (by decide)).mp hc
      have h1 := hlo _ hd
      have h2 := hhi _ hd
      exact List.mem_range'_1.mpr (by omega)
    · exact (quotientRow_ordered xs 73 (by decide) hg).imp (fun h=>Nat.le_of_lt h)
    · exact List.pairwise_le_range' _
  have hc := top_layer_congruence 73 0 840 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 73)).mp hr with h|h <;> omega)
    hpos he (by
      intro d hd hv
      have hweight : ∀ c∈List.range' 3 6,c∣840 := by decide +kernel
      apply hweight
      apply hsub.subset
      exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩)
  have hm : ((quotientRow xs 73).map (fun c=>840/c)).sum%73=0 := by
    apply Nat.mod_eq_zero_of_dvd
    simpa [quotientRow,Function.comp_def] using hc
  have cert : ∀ ks∈choices (List.range' 3 6),
      (ks.map (fun c=>840/c)).sum%73=0 → ks∈[[],[6,7,8]] := by decide +kernel
  have hp := cert _ (mem_choices_of_sublist hsub) hm
  have h7 : 7∈quotientRow xs 73 := (quotientRow_mem xs 73 7 (by decide)).mpr h511
  have hh : quotientRow xs 73=[6,7,8] := by
    rcases List.mem_cons.mp hp with e|e
    · rw [e] at h7; simp at h7
    · simpa using e
  exact ⟨(quotientRow_mem xs 73 6 (by decide)).mp (by simp [hh]),
      h511,(quotientRow_mem xs 73 8 (by decide)).mp (by simp [hh])⟩
#print axioms packet73_dyadic_forced
end Erdos287
