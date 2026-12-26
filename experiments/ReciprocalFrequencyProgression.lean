import FourierEnergyCount
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- The integer representative of an inverse-frequency residue
    creates a factorization of one member of a short progression.
    The sign of the representative is unrestricted. -/
theorem inverse_frequency_progression (p t j U H:ℕ) (a:ℤ)
    (hp:0<p) (ht:0<t ∧ t<p) (hj:0<j ∧ j≤H)
    (ha:|a|≤U) (hmod:(p:ℤ)∣(j:ℤ)*a-t) :
    ∃ s:ℤ,(j:ℤ)*a=(t:ℤ)+s*p ∧
      |s| *(p:ℤ)≤(H*U+p:ℕ) ∧ (t:ℤ)+s*p≠0 := by
  obtain ⟨s,hs⟩ := hmod
  have hp' : (0:ℤ)<p := by exact_mod_cast hp
  have ht0 : (0:ℤ)<t := by exact_mod_cast ht.1
  have htp : (t:ℤ)<p := by exact_mod_cast ht.2
  have hj0 : (0:ℤ)<j := by exact_mod_cast hj.1
  have hjH : (j:ℤ)≤H := by exact_mod_cast hj.2
  have he : (j:ℤ)*a=(t:ℤ)+s*p := by linarith [hs]
  refine ⟨s,he,?_,?_⟩
  · have h1 : |(j:ℤ)*a|≤(H*U:ℕ) := by
      rw [abs_mul,abs_of_pos hj0,Nat.cast_mul]
      exact mul_le_mul hjH ha (abs_nonneg _) (by positivity)
    have h2 : |s*(p:ℤ)|≤|(j:ℤ)*a|+|(t:ℤ)| := by
      have he' : s*(p:ℤ)=(j:ℤ)*a-t := by linarith [hs]
      rw [he']
      simpa [sub_eq_add_neg,abs_neg] using (abs_add_le ((j:ℤ)*a) (-(t:ℤ)))
    rw [abs_mul,abs_of_pos hp',abs_of_pos ht0] at h2
    push_cast at h1 ⊢
    linarith
  · intro h
    have h0 : (p:ℤ)∣(t:ℤ) := ⟨-s,by linarith [h]⟩
    have hh:=Int.le_of_dvd ht0 h0
    omega

/-- A hypothetical bound on the number of progression factors,
    combined with half-energy concentration, bounds row support.
    This is the deterministic counting part independent of Fourier. -/
theorem progression_energy_support
    (J:Finset ℕ) (u:ℕ→ℤ) (E:ℝ) (V:Finset ℤ) (R B:ℕ)
    (hE:0≤E) (hne:J.Nonempty)
    (henergy:∑ j∈J,(u j:ℝ)^2≤E)
    (hJ:∀ j∈J,0<j)
    (hV:∀ j∈J,(u j:ℝ)^2≤2*E/J.card→(j:ℤ)*u j∈V)
    (hR:∀ v∈V,(J.filter (fun j : ℕ=>(j:ℤ)∣v)).card≤R)
    (hB:V.card≤B) :
    J.card≤2*B*R := by
  exact (inverse_low_energy_count J u E V R hE hne henergy hJ hV hR).trans
    (Nat.mul_le_mul_right R (Nat.mul_le_mul_left 2 hB))

#print axioms inverse_frequency_progression
#print axioms progression_energy_support
end Erdos287
