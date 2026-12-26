import InverseActualEnergy
open scoped BigOperators
namespace Erdos287

/-- Convenient sufficient numerical thresholds for the exact
    Fourier gap. This separates the asymptotic logarithmic
    estimates from the core finite Fourier theorem. -/
theorem easy_fourier_gap (p N:ℕ) (E:ℝ)
    (hp:0<p) (hsize:2*(p:ℝ)<(2:ℝ)^N)
    (hdecay:Real.exp (-2*E)≤1/(2*(p:ℝ))) :
    (p:ℝ)+(p-1:ℕ)*((2:ℝ)^N*Real.exp (-2*E))<(2:ℝ)^N := by
  have hpq : (0:ℝ)<p := by exact_mod_cast hp
  have h1 : ((p-1:ℕ):ℝ)≤p := by exact_mod_cast Nat.sub_le p 1
  have hprod : ((p-1:ℕ):ℝ)*((2:ℝ)^N*Real.exp (-2*E))≤(2:ℝ)^N/2 := by
    calc
      _≤(p:ℝ)*((2:ℝ)^N*Real.exp (-2*E)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _≤(p:ℝ)*((2:ℝ)^N*(1/(2*(p:ℝ)))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdecay (by positivity)) hpq.le
      _=_ := by field_simp
  linarith

/-- For an actual zero-sum-free inverse-cofactor row, these elementary
    numerical thresholds guarantee a nonzero low-energy frequency. -/
theorem inverse_low_energy_easy (p:ℕ) [Fact p.Prime]
    (J:Finset ℕ) (H:ℕ) (E:ℝ)
    (hJ:∀ j∈J,0<j ∧ j≤H ∧ j<p)
    (hzero:∀ S⊆J,S.Nonempty→(∑ j∈S,(j:ZMod p)⁻¹)≠0)
    (hsize:2*(p:ℝ)<(2:ℝ)^J.card)
    (hdecay:Real.exp (-2*E)≤1/(2*(p:ℝ))) :
    ∃ t:ZMod p,t≠0 ∧
      (∑ j∈J,(((t*(j:ZMod p)⁻¹).valMinAbs:ℝ)/p)^2)<E ∧
      ∀ j∈J,(p:ℤ)∣(j:ℤ)*(t*(j:ZMod p)⁻¹).valMinAbs-(t.val:ℕ) :=
  inverse_cofactor_low_energy p J H E hJ hzero
    (easy_fourier_gap p J.card E (Fact.out : Nat.Prime p).pos hsize hdecay)

#print axioms easy_fourier_gap
#print axioms inverse_low_energy_easy
end Erdos287
