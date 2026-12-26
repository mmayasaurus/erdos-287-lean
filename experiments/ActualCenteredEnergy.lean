import CenteredCharacterNorm
import Mathlib.Data.ZMod.ValMinAbs
open scoped BigOperators
namespace Erdos287

/-- The canonical centered representative divided by the modulus
    lies in [-1/2,1/2]. -/
theorem centered_ratio_bound (p:ℕ) [NeZero p] (r:ZMod p) :
    |(r.valMinAbs:ℝ)/p|≤1/2 := by
  have hp : (0:ℝ)<p := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne p))
  have hh := r.valMinAbs_mem_Ioc
  have hl : -(p:ℝ)<(r.valMinAbs:ℝ)*2 := by exact_mod_cast hh.1
  have hu : (r.valMinAbs:ℝ)*2≤p := by exact_mod_cast hh.2
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ hp).2
    linarith
  · apply (div_le_iff₀ hp).2
    linarith

/-- Actual low-energy frequency theorem: standard cyclic character
    factors, with canonical representatives, fulfill all norm
    hypotheses of the finite energy bridge. -/
theorem actual_zero_free_low_energy (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) (E:ℝ)
    (hzero:∀ S⊆J,S.Nonempty→(∑ j∈S,w j)≠0)
    (hgap:(p:ℝ)+(p-1:ℕ)*((2:ℝ)^J.card*Real.exp (-2*E))<(2:ℝ)^J.card) :
    ∃ t:ZMod p,t≠0 ∧ ∑ j∈J,(((t*w j).valMinAbs:ℝ)/p)^2<E := by
  apply zero_free_low_energy_frequency p J w
    (fun t j=>((t*w j).valMinAbs:ℝ)/p) E hzero _ _ hgap
  · intro t j hj
    exact centered_ratio_bound p (t*w j)
  · intro t j hj
    exact (character_norm_from_rep p (t*w j) (t*w j).valMinAbs (ZMod.coe_valMinAbs _)).le

#print axioms centered_ratio_bound
#print axioms actual_zero_free_low_energy
end Erdos287
