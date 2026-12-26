import MinimalClearInactive
import ClearReciprocalMass
open scoped BigOperators
namespace Erdos287

/-- Conditional on a passing high test, choose a minimal passing
    mask whose reciprocal mass is bounded in terms of all active
    sites. Stronger per-row zero-sum-free estimates can subsequently
    sharpen this clear-site bound. -/
theorem minimal_mass_active_envelope
    (rows : Finset ℕ) (m : ℕ→ℕ) (a b D : ℕ) (ha:2≤a)
    (hex : ∃ S⊆Finset.Icc a b,gapSafe S a b ∧
      ∀ r∈rows,(∑ n∈S,D/n)%(m r)=D%(m r)) :
    ∃ S⊆Finset.Icc a b,gapSafe S a b ∧
      (∀ r∈rows,(∑ n∈S,D/n)%(m r)=D%(m r)) ∧
      3*(∑ n∈S,(1:ℚ)/n)≤2*(∑ n∈Finset.Icc a b,(1:ℚ)/n)+
        (∑ n∈rows.biUnion (fun r=>highSupport (Finset.Icc a b) D (m r)),(1:ℚ)/n)+
        1/(a:ℚ)+1/(b:ℚ)+2*(1/((a:ℚ)*(a-1)))*(Finset.Icc a b\S).card := by
  obtain ⟨S,hS,hg,hr,hclear⟩ := minimal_clear_active rows m a b D hex
  refine ⟨S,hS,hg,hr,?_⟩
  have h := reciprocal_clear_mass_envelope S a b ha hS
  have hh : (∑ n∈clearSites S a b,(1:ℚ)/n) ≤ (∑ n∈rows.biUnion (fun r=>highSupport (Finset.Icc a b) D (m r)),(1:ℚ)/n) :=
    Finset.sum_le_sum_of_subset_of_nonneg hclear
    (fun n _ _=>by positivity)
  linarith

#print axioms minimal_mass_active_envelope
end Erdos287
