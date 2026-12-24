module
public import UniformPatternOmission
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem packet1137_389 : ∀ ks∈choices (List.range' 3 6),
    (ks.map (fun c=>840/c)).sum%389=0 → ks∈[[],[3,4,5,7]] := by decide +kernel
theorem packet1137_283 : ∀ ks∈choices (List.range' 5 8),
    (ks.map (fun c=>27720/c)).sum%283=0 → ks∈[[],[5,6,8,9,10,12]] := by decide +kernel
theorem packet1137_exclusion (xs : List Nat)
    (hg : smallGaps xs) (hp : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1137≤d) (hhi : ∀ d∈xs,d≤3411)
    (hl : ∃ d∈xs,d≤3112) (hr : ∃ d∈xs,3113≤d) : False := by
  -- Cover actual rows by extending the lower endpoint only to the preceding multiple.
  have hp389 : Nat.Prime 389 := by decide
  have hp283 : Nat.Prime 283 := by decide
  have h389 : quotientRow xs 389∈[[],[3,4,5,7]] := by
    have ho := quotientRow_ordered xs 389 (by decide) hg
    have hs : (quotientRow xs 389).Sublist (List.range' 3 6) := by
      apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
      · apply List.subperm_of_subset ho.nodup
        intro c hc
        have hd := (quotientRow_mem xs 389 c (by decide)).mp hc
        have h1 := hlo _ hd
        have h2 := hhi _ hd
        exact List.mem_range'_1.mpr (by omega)
      · exact ho.imp (fun h=>Nat.le_of_lt h)
      · exact List.pairwise_le_range' _
    have hc := top_layer_congruence 389 0 840 xs (by decide)
      (by intro r hr h1 h2; rcases (Nat.dvd_prime hp389).mp hr with h|h <;> omega)
      hp he (by
        intro d hd hv
        apply (show ∀ c∈List.range' 3 6,c∣840 by decide +kernel)
        apply hs.subset
        exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,by simpa using (decide_eq_true hv)⟩,by simp⟩)
    exact packet1137_389 _ (mem_choices_of_sublist hs) (Nat.mod_eq_zero_of_dvd (by simpa [quotientRow,Function.comp_def] using hc))
  have h283 : quotientRow xs 283∈[[],[5,6,8,9,10,12]] := by
    have ho := quotientRow_ordered xs 283 (by decide) hg
    have hs : (quotientRow xs 283).Sublist (List.range' 5 8) := by
      apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
      · apply List.subperm_of_subset ho.nodup
        intro c hc
        have hd := (quotientRow_mem xs 283 c (by decide)).mp hc
        have h1 := hlo _ hd
        have h2 := hhi _ hd
        exact List.mem_range'_1.mpr (by omega)
      · exact ho.imp (fun h=>Nat.le_of_lt h)
      · exact List.pairwise_le_range' _
    have hc := top_layer_congruence 283 0 27720 xs (by decide)
      (by intro r hr h1 h2; rcases (Nat.dvd_prime hp283).mp hr with h|h <;> omega)
      hp he (by
        intro d hd hv
        apply (show ∀ c∈List.range' 5 8,c∣27720 by decide +kernel)
        apply hs.subset
        exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,by simpa using (decide_eq_true hv)⟩,by simp⟩)
    exact packet1137_283 _ (mem_choices_of_sublist hs) (Nat.mod_eq_zero_of_dvd (by simpa [quotientRow,Function.comp_def] using hc))
  exact pattern_pair_exclusion xs 389 283 8 11 _ _
    (by decide) (by decide) hg h389 h283 (by decide) (by decide) (by decide) hl hr
#print axioms packet1137_exclusion
end Erdos287
