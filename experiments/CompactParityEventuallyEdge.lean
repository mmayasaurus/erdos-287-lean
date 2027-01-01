import CompactParityQuantitativeEdge
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter
open scoped Topology BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- The finite transfer only needs a sublinear interval length.
Once the exceptional sets are small enough and supplied at every
large scale, the power-rate endpoint bound follows uniformly. -/
theorem eventually_trimmed_prime_edge (theta:ℝ) (htheta:theta<1) :
    ∀ᶠ m:ℝ in atTop,∀ (M a h:ℕ), (M:ℝ)=m → 0<h →
      0<a → 2*a≤M → (h:ℝ)≤m^theta →
    ∀ (S B C:Finset ℕ),
      25*(B.card+2*C.card)≤M →
      (∀ n∈Finset.Ico (7*M/10) (8*M/10),n∉B→
        ∃ p:ℕ,p.Prime∧n<p∧p≤n+h) →
      (∀ n∈Finset.Ico (7*M/10) (8*M/10),(n+h)/2∉C→
        ∃ q:ℕ,q.Prime∧(n+h)/2<q∧q≤(n+h)/2+h) →
      (∀ d∈S,0<d∧d≤M) → compactGapSafe S a M → gridMass S=1 →
      ((M+1:ℕ):ℝ)/((a+1:ℕ):ℝ) ≤ Real.exp (2-1/(100*m^theta)) := by
  have hsmall : ∀ᶠ m:ℝ in atTop,60*m^theta≤m := by
    have ht := tendsto_rpow_atTop (by linarith : 0<1-theta)
    filter_upwards [ht.eventually_ge_atTop (60:ℝ),eventually_gt_atTop (0:ℝ)] with m hm hm0
    have hp := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hm0.le theta)
    change 60*m^theta≤m^(1-theta)*m^theta at hp
    rwa [←Real.rpow_add hm0,show (1-theta)+theta=1 by ring,Real.rpow_one] at hp
  filter_upwards [hsmall,eventually_ge_atTop (1000:ℝ)] with m hm hM
  intro M a h hme hh ha haM hmh S B C hbudget hbig hhalf hS hg hsum
  have hM' : 1000≤M := by rw [←hme] at hM; exact_mod_cast hM
  have hsmall' : 60*h≤M := by
    have h := (mul_le_mul_of_nonneg_left hmh (by norm_num:(0:ℝ)≤60)).trans hm
    rw [←hme] at h
    exact_mod_cast h
  rw [←hme]
  exact trimmed_prime_band_edge S B C a M h theta hh hM' ha haM hsmall' hbudget hbig hhalf hS hg
    (by rwa [hme]) hsum

#print axioms eventually_trimmed_prime_edge
end Erdos287.CompactPole
