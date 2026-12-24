module
public import UniformPatternOmission
public import PacketGrid
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem packet31_2_5 : ∀ ks∈choices (List.range' 2 4),
    (ks.map (fun c=>60/c)).sum%31=0 → ks∈[[],[2,3,5]] := by decide +kernel
theorem packet60_grid_exclusion (xs : List Nat) (hg : smallGaps xs)
    (hp : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,60≤d) (hhi : ∀ d∈xs,d≤162)
    (hl : ∃ d∈xs,d≤124) (hr : ∃ d∈xs,125≤d) : False := by
  have hprime : Nat.Prime 31 := by decide
  have hs : (quotientRow xs 31).Sublist (List.range' 2 4) := by
    have ho := quotientRow_ordered xs 31 (by decide) hg
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · apply List.subperm_of_subset ho.nodup
      intro c hc
      have hd := (quotientRow_mem xs 31 c (by decide)).mp hc
      have h1 := hlo _ hd
      have h2 := hhi _ hd
      exact List.mem_range'_1.mpr (by omega)
    · exact ho.imp (fun h=>Nat.le_of_lt h)
    · exact List.pairwise_le_range' _
  have hc := top_layer_congruence 31 0 60 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime hprime).mp hr with h|h <;> omega)
    hp he (by
      intro d hd hv
      apply (show ∀ c∈List.range' 2 4,c∣60 by decide +kernel)
      apply hs.subset
      exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,by simpa using (decide_eq_true hv)⟩,by simp⟩)
  have hpat := packet31_2_5 _ (mem_choices_of_sublist hs)
    (Nat.mod_eq_zero_of_dvd (by simpa [quotientRow,Function.comp_def] using hc))
  have hzero : 124∉xs := pattern_family_omission xs 31 4 [[],[2,3,5]] (by decide) hpat (by decide)
  have h125 : 125∈xs := (interior_pair_present xs 124 hg hl hr).resolve_left hzero
  -- 125 is the unique multiple of 125 in the interval; its presence contradicts the top 5 layer.
  have htop := top_layer_congruence 5 2 1 xs (by decide)
    (by intro r hr h1 h2; have p5 : Nat.Prime 5 := by decide
        rcases (Nat.dvd_prime p5).mp hr with h|h <;> omega)
    hp he (by
      intro d hd hv
      have h1 := hlo d hd
      have h2 := hhi d hd
      norm_num at hv ⊢
      obtain ⟨k,hk⟩ := hv
      have hdk : d=125*k := hk
      have hk1 : k=1 := by omega
      simp [hdk,hk1])
  have hrow : (quotientRow xs 125).Sublist [1] := by
    have ho := quotientRow_ordered xs 125 (by decide) hg
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · apply List.subperm_of_subset ho.nodup
      intro c hc
      have hd := (quotientRow_mem xs 125 c (by decide)).mp hc
      have h1 := hlo _ hd
      have h2 := hhi _ hd
      simp
      omega
    · exact ho.imp (fun h=>Nat.le_of_lt h)
    · decide
  have hmem : 1∈quotientRow xs 125 := (quotientRow_mem xs 125 1 (by decide)).mpr (by simpa using h125)
  have hEq : quotientRow xs 125=[1] := by
    have h := mem_choices_of_sublist hrow
    simp [choices] at h
    rcases h with h|h
    · rw [h] at hmem; simp at hmem
    · exact h
  have hh : 5∣((quotientRow xs 125).map (fun c=>1/c)).sum := by simpa [quotientRow,Function.comp_def] using htop
  rw [hEq] at hh
  norm_num at hh
#print axioms packet60_grid_exclusion
end Erdos287
