import XingDyadicPhaseEnergy
import XingPhaseCosineEnergy
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- High-frequency Fourier-product decay for the explicit dyadic benchmark. -/
theorem xing_dyadic_cosine_decay (k:ℕ) (hk:64≤k) :
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ B:Finset ℕ,∀ f:ℤ,
      B.card≤2^(2*h) →
      (2:ℤ)^(2*h)<2*f →
      2*f+(2:ℤ)^(2*h)<2*(xingOddLCM (2^y):ℤ) →
      (∏ n∈((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣xingOddLCM (2^y))\B,
          |Real.cos (Real.pi*((xingDist f n).toNat:ℝ)/n)|)≤
        Real.exp (-((2:ℝ)^(h/2))/2) := by
  filter_upwards [xing_dyadic_phase_energy k hk] with h hh
  obtain ⟨y,hy,he⟩:=hh
  refine ⟨y,hy,?_⟩
  intro B f hb hf hQ
  have h:=xing_energy_cosine_bound _ f ((2:ℚ)^(h/2))
    (fun n hn=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2.1)
    (he B f hb hf hQ)
  push_cast at h
  exact h

#print axioms xing_dyadic_cosine_decay
end Erdos287
