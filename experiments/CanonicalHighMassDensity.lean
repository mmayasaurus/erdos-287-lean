import CanonicalHighProduct
open scoped BigOperators
namespace Erdos287

/-- The gap-safe masks passing an actual quotient-LCM high test have
arbitrarily fine reciprocal-mass density between any two passing masks
on bounded-ratio intervals, at sufficiently large scales. The tolerance
is fixed before the threshold is chosen. -/
theorem canonical_high_mass_density (Q:ℕ) (hQ:0<Q) :
    ∃ B0:ℕ,∀ M X:ℕ,0<M→0<X→X≤M→B0≤Nat.log 2 M→M≤X*X→M^11≤X^20→
      ∀ (A A':Finset ℕ) (a:ℕ) (z:ℚ),
      gapSafe A a M→gapSafe A' a M→A⊆Finset.Icc a M→A'⊆Finset.Icc a M→0<a→
      ((∑ n∈A',Nat.lcmUpto M/n)≡(∑ n∈A,Nat.lcmUpto M/n) [MOD Nat.lcmUpto M/Nat.lcmUpto X])→
      (∑ n∈A,(1:ℚ)/n)≤z→z≤(∑ n∈A',(1:ℚ)/n)→
      ∃ V⊆Finset.Icc a M,gapSafe V a M ∧
        ((∑ n∈V,Nat.lcmUpto M/n)≡(∑ n∈A,Nat.lcmUpto M/n) [MOD Nat.lcmUpto M/Nat.lcmUpto X]) ∧
        |(∑ n∈V,(1:ℚ)/n)-z|≤((4*M+Q:ℕ):ℚ)/(Q*a) := by
  obtain ⟨B0,h⟩ := canonical_high_interpolation Q hQ
  refine ⟨B0,?_⟩
  intro M X hM hX hXM hb hsq hpow A A' a z hA hA' hAI hA'I ha hpass hlo hhi
  obtain ⟨V,hV,hg,hp,he⟩ := h M X hM hX hb hsq hpow A A' a z hA hA' hAI hA'I ha
    ((canonical_high_product_iff _ _ _ _ hXM).mp hpass) hlo hhi
  exact ⟨V,hV,hg,(canonical_high_product_iff _ _ _ _ hXM).mpr hp,he⟩
#print axioms canonical_high_mass_density
end Erdos287
