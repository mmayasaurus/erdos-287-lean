import XingGrowingGapTargetLoss
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- For the exact target 1, no grid assumption remains. The
exponential suppression has an arbitrarily large fixed coefficient
in its M/log M exponent as the endpoint grows. This is a bound on
the relative number of solutions, not a proof that there are none. -/
theorem xing_integral_target_super_loss (k:ℕ):
    ∃ B:ℕ,∀ M≥B,∀ a:ℕ,∀ A:Finset (Finset ℕ),
      0<a→2*a≤M→
      (∀ T∈A,T⊆Finset.Icc a M∧gapSafe T a M∧(∑ n∈T,(1:ℚ)/n)=1)→
      ∃ F⊆Finset.Icc a M,
        (k:ℝ)*(M:ℝ)≤(F.card:ℝ)*Real.log M∧
        A.card*2^F.card ≤ (((Finset.Icc a M).powerset).filter (fun T=>gapSafe T a M)).card := by
  obtain ⟨B,hB⟩:=xing_growing_gap_target_loss (32*k)
  refine ⟨B,?_⟩
  intro M hM a A ha haM hA
  obtain ⟨F,hF,hcount,hbound⟩:=hB M hM 1 0 a A ha haM (by push_cast;positivity)
    (fun p hp _=>fun hd=>hp.ne_one (Nat.dvd_one.mp hd)) (fun T hT=>by
      obtain ⟨h1,h2,h3⟩:=hA T hT
      exact ⟨h1,h2,by rw [h3];simp⟩)
  refine ⟨F,hF,?_,hbound⟩
  push_cast at hcount
  linarith
#print axioms xing_integral_target_super_loss
end
end Erdos287
