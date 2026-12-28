import PrimeHoleOmissionDensity
open scoped BigOperators Topology
open Filter
namespace Erdos287
/-- A unit-multiple zero-free row inherits the quantitative
missing-target bound. This connects the geometry and the rate
without requiring all row-type machinery in the Fourier kernel. -/
theorem eventual_maximal_prime_omission_rate (D:ℕ) (hD:0<D):
    ∀ᶠ n:ℕ in atTop,∀ Q:ℕ,0<Q→Real.log (2*(Q:ℝ))≤n→
      ∀ J:Finset ℕ,∀ u:ZMod Q,
      (∀ E⊆J,∀ z:ZMod Q,(∀ X⊆E,∑ q∈X,(q:ZMod Q)⁻¹ ≠ z)→
        (E.card:ℝ)<2*Real.log (2*(Q:ℝ)) ∨
        (E.card:ℝ)≤28*(2*n:ℕ) ∨
        (E.card:ℝ)^3≤128*((2*n:ℕ):ℝ)^2*(2*(n:ℝ)^5)^2*Real.log (2*(Q:ℝ)))→
      (∀ X⊆J,X.Nonempty → ∑ q∈X,u*(q:ZMod Q)⁻¹ ≠ 0)→
      (J.card:ℝ)≤((n:ℝ)^5)/(D*Real.log (2*(n:ℝ)^5)) := by
  filter_upwards [eventual_prime_hole_omission_density D hD] with n hn
  intro Q hQ hlog J u hFourier hzero
  apply hn Q hQ hlog J hFourier
  intro X hX hne he
  apply hzero X hX hne
  rw [←Finset.mul_sum,he,mul_zero]
#print axioms eventual_maximal_prime_omission_rate
end Erdos287
