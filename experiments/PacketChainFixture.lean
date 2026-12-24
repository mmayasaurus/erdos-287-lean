module
public import PacketDyadicTrigger
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- The unique maximal 3-power is excluded; at the next occupied
level its exclusion forces a further omission. The gap rule and
a distinct odd-prime packet propagate that omission to four members. -/
theorem packet673_triadic_trigger (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,4422≤d) (hhi : ∀ d∈xs,d≤10171)
    (hl : ∃ d∈xs,d≤8748) (hr : ∃ d∈xs,8749≤d) :
    4711∈xs ∧ 8076∈xs ∧ 8749∈xs ∧ 10095∈xs := by
  have habs6561 := absent_of_bounded_multiples 3 7 1 1 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hr with h|h <;> omega) (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have h6561 : 6561∉xs := fun h=>habs6561 _ h (by decide)
  have habs8748 := absent_with_cofactor_cover 3 6 4 xs [4] (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hr with h|h <;> omega) (smallGaps_nodup _ hg) hpos he
    (by intro d hd hv
        have h1 := hlo d hd
        have h2 := hhi d hd
        obtain ⟨c,hc⟩ := hv
        norm_num at hc
        have hn : c≠3 := by intro eq; apply h6561; simpa [hc,eq] using hd
        have h4 : c=4 := by omega
        simp [hc,h4])
    (by decide) (by decide)
  have h8748 : 8748∉xs := fun h=>habs8748 _ h (by decide)
  have h8749 := (interior_pair_present xs 8748 hg hl hr).resolve_left h8748
  have hsub : (quotientRow xs 673).Sublist (List.range' 7 9) := by
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · apply List.subperm_of_subset (quotientRow_ordered xs 673 (by decide) hg).nodup
      intro c hc
      have hd := (quotientRow_mem xs 673 c (by decide)).mp hc
      have h1 := hlo _ hd
      have h2 := hhi _ hd
      exact List.mem_range'_1.mpr (by omega)
    · exact (quotientRow_ordered xs 673 (by decide) hg).imp (fun h=>Nat.le_of_lt h)
    · exact List.pairwise_le_range' _
  have hc := top_layer_congruence 673 0 360360 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 673)).mp hr with h|h <;> omega)
    hpos he (by
      intro d hd hv
      have hweight : ∀ c∈List.range' 7 9,c∣360360 := by decide +kernel
      apply hweight
      apply hsub.subset
      exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩)
  have hm : ((quotientRow xs 673).map (fun c=>360360/c)).sum%673=0 := by
    apply Nat.mod_eq_zero_of_dvd
    simpa [quotientRow,Function.comp_def] using hc
  have cert : ∀ ks∈choices (List.range' 7 9),
      (ks.map (fun c=>360360/c)).sum%673=0 → ks∈[[],[7,12,13,15]] := by decide +kernel
  have hp := cert _ (mem_choices_of_sublist hsub) hm
  have h13 : 13∈quotientRow xs 673 := (quotientRow_mem xs 673 13 (by decide)).mpr h8749
  have hh : quotientRow xs 673=[7,12,13,15] := by
    rcases List.mem_cons.mp hp with e|e
    · rw [e] at h13; simp at h13
    · simpa using e
  exact ⟨(quotientRow_mem xs 673 7 (by decide)).mp (by simp [hh]),
    (quotientRow_mem xs 673 12 (by decide)).mp (by simp [hh]),h8749,
    (quotientRow_mem xs 673 15 (by decide)).mp (by simp [hh])⟩
#print axioms packet673_triadic_trigger
end Erdos287
