import XingPhaseCosineEnergy
open scoped BigOperators
namespace Erdos287

/-- For frequencies below half the smallest denominator, no wrapping
occurs. The energy is bounded below by the size of the surviving pool. -/
theorem xing_low_frequency_energy (S B:Finset ℕ) (L M:ℕ) (f:ℤ)
    (hf:0≤f) (hsmall:2*f≤(L:ℤ)) (hM:0<M)
    (hS:∀ n∈S,0<n∧L≤n∧n≤M) :
    ((S\B).card:ℚ)*((2:ℚ)*f.toNat/M)^2≤
      ∑ n∈S\B,((2:ℚ)*(xingDist f n).toNat/n)^2 := by
  calc
    _=∑ _n∈S\B,((2:ℚ)*f.toNat/M)^2:=by simp
    _≤_:=by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hn0,hnL,hnM⟩:=hS n (Finset.mem_sdiff.mp hn).1
      have hnI:(0:ℤ)<n:=by exact_mod_cast hn0
      have hnLI:(L:ℤ)≤n:=by exact_mod_cast hnL
      have hfN:f<(n:ℤ):=by omega
      have hd:xingDist f n=f:=by
        unfold xingDist
        rw [Int.emod_eq_of_lt hf hfN,min_eq_left (by omega)]
      rw [hd]
      apply pow_le_pow_left₀ (by positivity)
      have hnQ:(0:ℚ)<n:=by exact_mod_cast hn0
      have hMQ:(0:ℚ)<M:=by exact_mod_cast hM
      apply (div_le_div_iff₀ hMQ hnQ).mpr
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnM) (by positivity)

#print axioms xing_low_frequency_energy
end Erdos287
