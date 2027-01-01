import XingShortRowQuotient
import XingParityWallReserve
import AnchorQuantitativePrimeBand
open scoped BigOperators
namespace Erdos287

/-- The two-carrier obstruction applies even if the smaller prime lies
inside the interval. Every prime double above 2M/3 must be omitted,
so the parity baseline has a quantitative exception cost throughout
its viable reciprocal-mass range. -/
theorem xing_short_rows_parity_budget : ∃ B:ℕ,∀ M≥B,∀ a Y:ℕ,∀ F:Finset ℕ,
    0<a→0<Y→3*Y≤M→3*a≤2*M→
    Nat.lcmUpto M/xingOddLCM Y∣∑ n∈xingParityBaseline a M F,Nat.lcmUpto M/n →
    (M:ℝ)/12≤(F.card:ℝ)*Real.log M := by
  obtain ⟨B,hB⟩:=eventually_prime_count_band (1/3) (1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max B 12,?_⟩
  intro M hM a Y F ha hY hYM hA hpass
  obtain ⟨P,hcount,hP⟩:=hB M ((le_max_left _ _).trans hM)
  have hM12:12≤M:=(le_max_right _ _).trans hM
  let A:=xingParityBaseline a M F
  have hpos:∀ n∈A,0<n∧n≤M:=by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · have hh: a≤n∧n≤M:=Finset.mem_Icc.mp (Finset.mem_filter.mp h).1
      exact ⟨by omega,hh.2⟩
    · have hh: a≤n∧n≤M:=Finset.mem_Icc.mp (Finset.mem_filter.mp h).1
      exact ⟨by omega,hh.2⟩
  have hsub:P.image (fun p=>2*p)⊆F:=by
    intro n hn
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hpr,hl,hu⟩:=hP p hp
    have hl':M<3*p:=by exact_mod_cast (show (M:ℝ)<3*(p:ℝ) by linarith)
    have hu':2*p≤M:=by exact_mod_cast (show 2*(p:ℝ)≤(M:ℝ) by linarith)
    have hnon:2*p∉A:=(xing_short_row_quotient A Y M p hY (by omega) hpr (by omega) (by omega) hu' hl' hpos hpass).2
    by_contra hf
    exact hnon (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hu'⟩,by omega,hf⟩))
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective P (fun x y h=>by omega)] at hc
  have hcr:(P.card:ℝ)≤F.card:=by exact_mod_cast hc
  have hlog:0≤Real.log (M:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤M by omega))
  have ht:=mul_le_mul_of_nonneg_right hcr hlog
  norm_num at hcount
  linarith

#print axioms xing_short_rows_parity_budget
end Erdos287
