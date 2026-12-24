module
public import PacketFiveResidual
public import GapRangeSecant
public import CofactorCoverage
@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Erdos287
theorem packet_filter_split (xs : List Nat) (P : Nat→Bool) :
    unitSum xs=unitSum (xs.filter P)+unitSum (xs.filter (fun d=> !P d)) := by
  induction xs with
  | nil => simp [unitSum]
  | cons a xs ih =>
    simp [unitSum] at ih
    cases h : P a <;> simp [h,unitSum] <;> rw [ih] <;> ring

theorem five_packet_residual_exact (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587)
    (hr : ∃ d∈xs,512≤d) :
    unitSum (xs.filter (fun d=>decide (d∉fivePacketSites)))=(23:Rat)/24 := by
  have hs := (unitSum_one_iff xs hpos).mpr he
  have hl : ∃ d∈xs,d≤268 := by
    by_contra hn
    have hsub : ∀ d∈xs,d∈List.range' 269 319 := by
      intro d hd
      have hmin : 269≤d := by by_contra hh; exact hn ⟨d,hd,by omega⟩
      have hmax := hhi d hd
      exact List.mem_range'_1.mpr (by omega)
    have hw := rat_weighted_domination (fun n=>(1:Rat)/(n:Rat)) xs _
      (smallGaps_nodup _ hg) hsub (fun n=>div_nonneg (by decide) (Nat.cast_nonneg n))
    change unitSum xs≤unitSum (List.range' 269 319) at hw
    have ht : unitSum (List.range' 269 319)<1 := by decide +kernel
    rw [hs] at hw
    exact (not_lt_of_ge hw) ht
  have hF := five_packet_sites_forced xs hg hpos he hlo hhi hl hr
  let ys := xs.filter (fun d=>decide (d∈fivePacketSites))
  have hy : ys=fivePacketSites := by
    have h1 : ys.Sublist fivePacketSites := by
      apply sorted_subset_sublist
      · exact (smallGaps_ordered xs hg).filter _
      · decide
      · intro d hd
        exact of_decide_eq_true (List.mem_filter.mp hd).2
    have h2 : fivePacketSites.Sublist ys := by
      apply sorted_subset_sublist
      · decide
      · exact (smallGaps_ordered xs hg).filter _
      · intro d hd
        exact List.mem_filter.mpr ⟨hF d hd,decide_eq_true hd⟩
    exact h1.antisymm h2
  have hsp := packet_filter_split xs (fun d=>decide (d∈fivePacketSites))
  change unitSum xs=unitSum ys+unitSum (xs.filter (fun d=> !decide (d∈fivePacketSites))) at hsp
  rw [hs,hy,five_packet_sites_mass] at hsp
  have hh : (fun d : Nat=> !decide (d∈fivePacketSites))=(fun d=>decide (d∉fivePacketSites)) := by
    funext d
    by_cases h : d∈fivePacketSites <;> simp [h]
  rw [hh] at hsp
  linarith
#print axioms packet_filter_split
#print axioms five_packet_residual_exact
end Erdos287
