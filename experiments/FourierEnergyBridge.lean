import FourierNormBridge
import CosineEnergyDecay
open scoped BigOperators
namespace Erdos287

/-- For any centered representative realization, an upper bound on
    the individual character norm implies a low-energy frequency
    in a zero-sum-free row. This combines the exact character
    inversion, triangle inequality, and Gaussian product decay. -/
theorem zero_free_low_energy_frequency (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) (x:ZMod p→ℕ→ℝ) (E:ℝ)
    (hzero:∀ S⊆J,S.Nonempty→(∑ j∈S,w j)≠0)
    (hx:∀ t:ZMod p,∀ j∈J,|x t j|≤1/2)
    (hnorm:∀ t:ZMod p,∀ j∈J,
      ‖1+ZMod.stdAddChar (t*w j)‖≤2*|Real.cos (Real.pi*x t j)|)
    (hgap:(p:ℝ)+(p-1:ℕ)*((2:ℝ)^J.card*Real.exp (-2*E))<(2:ℝ)^J.card) :
    ∃ t:ZMod p,t≠0 ∧ (∑ j∈J,(x t j)^2)<E := by
  obtain ⟨t,ht,hbig⟩ := zero_free_fourier_large_frequency p J w
    ((2:ℝ)^J.card*Real.exp (-2*E)) hzero hgap
  refine ⟨t,ht,?_⟩
  have hprod : ‖∏ j∈J,(1+ZMod.stdAddChar (t*w j))‖≤
      (2:ℝ)^J.card*Real.exp (-2*∑ j∈J,(x t j)^2) := by
    rw [norm_prod]
    calc
      _≤∏ j∈J,2*|Real.cos (Real.pi*x t j)| :=
        Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j hj=>hnorm t j hj)
      _=(2:ℝ)^J.card*(∏ j∈J,|Real.cos (Real.pi*x t j)|) := by rw [Finset.prod_mul_distrib,Finset.prod_const]
      _≤_ := mul_le_mul_of_nonneg_left (finite_cosine_energy_decay J (x t) (hx t)) (by positivity)
  by_contra! hn
  have hexp : Real.exp (-2*∑ j∈J,(x t j)^2)≤Real.exp (-2*E) :=
    Real.exp_le_exp.mpr (by linarith)
  have hh := hprod.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  exact (not_lt_of_ge hh) hbig

#print axioms zero_free_low_energy_frequency
end Erdos287
