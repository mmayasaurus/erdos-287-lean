import XingUniformGrowingBandConditions
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A uniform exact-target sparsity bound, with N growing as the
endpoint grows. There is no grid assumption at all for integral
target sums. The count is still relative, so nonexistence does
not follow. -/
theorem xing_growing_integral_count :
    ∃ B:ℕ,∀ M≥B,∀ N a:ℕ,∀ A:Finset (Finset ℕ),
      0<a→2*a≤M→(128:ℝ)*2^N≤Real.log (M:ℝ)→
      (∀ T∈A,T⊆Finset.Icc a M∧gapSafe T a M∧(∑ n∈T,(1:ℚ)/n)=1)→
      ∃ F⊆Finset.Icc a M,
        (N:ℝ)*(M:ℝ)/64≤(F.card:ℝ)*Real.log M∧
        A.card*2^F.card ≤ (((Finset.Icc a M).powerset).filter (fun T=>gapSafe T a M)).card := by
  obtain ⟨B,hB⟩:=xing_uniform_growing_band_conditions
  refine ⟨B,?_⟩
  intro M hM N a A ha haM hN hA
  obtain ⟨F,hF,hcount,hFactor⟩:=hB M hM N 1 0 a ha haM hN (by push_cast;positivity)
    (fun p hp _ hd=>hp.ne_one (Nat.dvd_one.mp hd))
  have hA':∀ T∈A,T⊆Finset.Icc a M∧gapSafe T a M∧(∑ n∈T,(1:ℚ)/n).den∣1:=by
    intro T hT
    obtain ⟨h1,h2,h3⟩:=hA T hT
    exact ⟨h1,h2,by rw [h3];simp⟩
  exact ⟨F,hF,hcount,xing_log_gap_target_fraction A a M 1 (8*2^N) F ha hF hFactor hA'⟩
#print axioms xing_growing_integral_count
end
end Erdos287
