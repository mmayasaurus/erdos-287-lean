module
public import PacketChainGeneral
public import PacketGrid
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem row59_five_pattern (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587) :
    quotientRow xs 59∈[[],[5, 6, 8]] := by
  have hsub : (quotientRow xs 59).Sublist (List.range' 4 6) := by
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · apply List.subperm_of_subset (quotientRow_ordered xs 59 (by decide) hg).nodup
      intro c hc
      have hd := (quotientRow_mem xs 59 c (by decide)).mp hc
      have h1 := hlo _ hd
      have h2 := hhi _ hd
      exact List.mem_range'_1.mpr (by omega)
    · exact (quotientRow_ordered xs 59 (by decide) hg).imp (fun h=>Nat.le_of_lt h)
    · exact List.pairwise_le_range' _
  have hc := top_layer_congruence 59 0 2520 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 59)).mp hr with h|h <;> omega)
    hpos he (by
      intro d hd hv
      have hweight : ∀ c∈List.range' 4 6,c∣2520 := by decide +kernel
      apply hweight
      apply hsub.subset
      exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩)
  have hm : ((quotientRow xs 59).map (fun c=>2520/c)).sum%59=0 := by
    apply Nat.mod_eq_zero_of_dvd
    simpa [quotientRow,Function.comp_def] using hc
  have cert : ∀ ks∈choices (List.range' 4 6),
      (ks.map (fun c=>2520/c)).sum%59=0 → ks∈[[],[5, 6, 8]] := by decide +kernel
  exact cert _ (mem_choices_of_sublist hsub) hm

theorem row67_five_pattern (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587) :
    quotientRow xs 67∈[[],[4, 5, 7, 8]] := by
  have hsub : (quotientRow xs 67).Sublist (List.range' 3 6) := by
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · apply List.subperm_of_subset (quotientRow_ordered xs 67 (by decide) hg).nodup
      intro c hc
      have hd := (quotientRow_mem xs 67 c (by decide)).mp hc
      have h1 := hlo _ hd
      have h2 := hhi _ hd
      exact List.mem_range'_1.mpr (by omega)
    · exact (quotientRow_ordered xs 67 (by decide) hg).imp (fun h=>Nat.le_of_lt h)
    · exact List.pairwise_le_range' _
  have hc := top_layer_congruence 67 0 840 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 67)).mp hr with h|h <;> omega)
    hpos he (by
      intro d hd hv
      have hweight : ∀ c∈List.range' 3 6,c∣840 := by decide +kernel
      apply hweight
      apply hsub.subset
      exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩)
  have hm : ((quotientRow xs 67).map (fun c=>840/c)).sum%67=0 := by
    apply Nat.mod_eq_zero_of_dvd
    simpa [quotientRow,Function.comp_def] using hc
  have cert : ∀ ks∈choices (List.range' 3 6),
      (ks.map (fun c=>840/c)).sum%67=0 → ks∈[[],[4, 5, 7, 8]] := by decide +kernel
  exact cert _ (mem_choices_of_sublist hsub) hm

theorem row71_five_pattern (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587) :
    quotientRow xs 71∈[[],[3, 5, 7]] := by
  have hsub : (quotientRow xs 71).Sublist (List.range' 3 6) := by
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · apply List.subperm_of_subset (quotientRow_ordered xs 71 (by decide) hg).nodup
      intro c hc
      have hd := (quotientRow_mem xs 71 c (by decide)).mp hc
      have h1 := hlo _ hd
      have h2 := hhi _ hd
      exact List.mem_range'_1.mpr (by omega)
    · exact (quotientRow_ordered xs 71 (by decide) hg).imp (fun h=>Nat.le_of_lt h)
    · exact List.pairwise_le_range' _
  have hc := top_layer_congruence 71 0 840 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 71)).mp hr with h|h <;> omega)
    hpos he (by
      intro d hd hv
      have hweight : ∀ c∈List.range' 3 6,c∣840 := by decide +kernel
      apply hweight
      apply hsub.subset
      exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩)
  have hm : ((quotientRow xs 71).map (fun c=>840/c)).sum%71=0 := by
    apply Nat.mod_eq_zero_of_dvd
    simpa [quotientRow,Function.comp_def] using hc
  have cert : ∀ ks∈choices (List.range' 3 6),
      (ks.map (fun c=>840/c)).sum%71=0 → ks∈[[],[3, 5, 7]] := by decide +kernel
  exact cert _ (mem_choices_of_sublist hsub) hm

theorem row73_five_pattern (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587) :
    quotientRow xs 73∈[[],[6, 7, 8]] := by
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
      (ks.map (fun c=>840/c)).sum%73=0 → ks∈[[],[6, 7, 8]] := by decide +kernel
  exact cert _ (mem_choices_of_sublist hsub) hm

theorem row83_five_pattern (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587) :
    quotientRow xs 83∈[[],[4, 5, 7]] := by
  have hsub : (quotientRow xs 83).Sublist (List.range' 3 5) := by
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · apply List.subperm_of_subset (quotientRow_ordered xs 83 (by decide) hg).nodup
      intro c hc
      have hd := (quotientRow_mem xs 83 c (by decide)).mp hc
      have h1 := hlo _ hd
      have h2 := hhi _ hd
      exact List.mem_range'_1.mpr (by omega)
    · exact (quotientRow_ordered xs 83 (by decide) hg).imp (fun h=>Nat.le_of_lt h)
    · exact List.pairwise_le_range' _
  have hc := top_layer_congruence 83 0 420 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 83)).mp hr with h|h <;> omega)
    hpos he (by
      intro d hd hv
      have hweight : ∀ c∈List.range' 3 5,c∣420 := by decide +kernel
      apply hweight
      apply hsub.subset
      exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩)
  have hm : ((quotientRow xs 83).map (fun c=>420/c)).sum%83=0 := by
    apply Nat.mod_eq_zero_of_dvd
    simpa [quotientRow,Function.comp_def] using hc
  have cert : ∀ ks∈choices (List.range' 3 5),
      (ks.map (fun c=>420/c)).sum%83=0 → ks∈[[],[4, 5, 7]] := by decide +kernel
  exact cert _ (mem_choices_of_sublist hsub) hm

def fivePacketSites : List Nat := [213, 268, 295, 332, 335, 354, 355, 415, 438, 469, 472, 497, 511, 536, 581, 584]

theorem five_packet_sites_mass : unitSum fivePacketSites=(1:Rat)/24 := by decide +kernel

theorem five_packet_sites_forced (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587)
    (hl : ∃ d∈xs,d≤268) (hr : ∃ d∈xs,512≤d) :
    ∀ d∈fivePacketSites,d∈xs := by
  have hp59 := row59_five_pattern xs hg hpos he hlo hhi
  have hp67 := row67_five_pattern xs hg hpos he hlo hhi
  have hp71 := row71_five_pattern xs hg hpos he hlo hhi
  have hp73 := row73_five_pattern xs hg hpos he hlo hhi
  have hp83 := row83_five_pattern xs hg hpos he hlo hhi
  have ha353 := absent_of_bounded_multiples 353 0 1 1 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 353)).mp hr with h|h <;> omega)
    (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have h353 : 353∉xs := fun hm=>ha353 _ hm (by decide)
  have ha269 := absent_of_bounded_multiples 269 0 2 2 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 269)).mp hr with h|h <;> omega)
    (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have h269 : 269∉xs := fun hm=>ha269 _ hm (by decide)
  have ha331 := absent_of_bounded_multiples 331 0 1 1 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 331)).mp hr with h|h <;> omega)
    (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have h331 : 331∉xs := fun hm=>ha331 _ hm (by decide)
  have ha2 := absent_of_bounded_multiples 2 8 1 1 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hr with h|h <;> omega)
    (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have h512 : 512∉xs := fun hm=>ha2 _ hm (by decide)
  have h498 : 498∉xs := pattern_family_omission xs 83 6 [[],[4,5,7]] (by decide) hp83 (by decide +kernel)
  have ht59 := packet_trigger_left xs [5, 6, 8] 59 6 353 (by decide) hg hp59 (by decide) h353 (by obtain ⟨d,hd,hn⟩ := hl; exact ⟨d,hd,by omega⟩) (by obtain ⟨d,hd,hn⟩ := hr; exact ⟨d,hd,by omega⟩)
  have ht67 := packet_trigger_right xs [4, 5, 7, 8] 67 4 (by decide) hg hp67 h269 (by obtain ⟨d,hd,hn⟩ := hl; exact ⟨d,hd,by omega⟩) (by obtain ⟨d,hd,hn⟩ := hr; exact ⟨d,hd,by omega⟩)
  have ht71 := packet_trigger_right xs [3, 5, 7] 71 7 (by decide) hg hp71 h498 (by obtain ⟨d,hd,hn⟩ := hl; exact ⟨d,hd,by omega⟩) (by obtain ⟨d,hd,hn⟩ := hr; exact ⟨d,hd,by omega⟩)
  have ht73 := packet_trigger_right xs [6, 7, 8] 73 7 (by decide) hg hp73 h512 (by obtain ⟨d,hd,hn⟩ := hl; exact ⟨d,hd,by omega⟩) (by obtain ⟨d,hd,hn⟩ := hr; exact ⟨d,hd,by omega⟩)
  have ht83 := packet_trigger_left xs [4, 5, 7] 83 4 331 (by decide) hg hp83 (by decide) h331 (by obtain ⟨d,hd,hn⟩ := hl; exact ⟨d,hd,by omega⟩) (by obtain ⟨d,hd,hn⟩ := hr; exact ⟨d,hd,by omega⟩)
  have hsite295 : 295∈xs := ht59 5 (by decide)
  have hsite354 : 354∈xs := ht59 6 (by decide)
  have hsite472 : 472∈xs := ht59 8 (by decide)
  have hsite268 : 268∈xs := ht67 4 (by decide)
  have hsite335 : 335∈xs := ht67 5 (by decide)
  have hsite469 : 469∈xs := ht67 7 (by decide)
  have hsite536 : 536∈xs := ht67 8 (by decide)
  have hsite213 : 213∈xs := ht71 3 (by decide)
  have hsite355 : 355∈xs := ht71 5 (by decide)
  have hsite497 : 497∈xs := ht71 7 (by decide)
  have hsite438 : 438∈xs := ht73 6 (by decide)
  have hsite511 : 511∈xs := ht73 7 (by decide)
  have hsite584 : 584∈xs := ht73 8 (by decide)
  have hsite332 : 332∈xs := ht83 4 (by decide)
  have hsite415 : 415∈xs := ht83 5 (by decide)
  have hsite581 : 581∈xs := ht83 7 (by decide)
  intro d hd
  simp [fivePacketSites] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
#print axioms five_packet_sites_mass
#print axioms five_packet_sites_forced
end Erdos287
