import OneUnitAbsorberTransfer
open scoped BigOperators
namespace Erdos287

/-- With a terminal interval of limited harmonic length, two
positive grid units cannot be supplied from a complete multiples
reserve, let alone a protected subset. -/
theorem multiple_reserve_one_unit_only (a b K:ℕ) (T:ℚ)
    (ha:0<a) (hK:0<K) (hco:(a+K-1)/K≤b/K)
    (hgrid:T.den∣K) (hpos:0<T)
    (hcap:(T:ℝ)≤∑ j∈Finset.Icc ((a+K-1)/K) (b/K),((K*j:ℕ):ℝ)⁻¹)
    (hlog:Real.log (b:ℝ)-Real.log (a:ℝ)+(K:ℝ)/a<2):
    T=1/K:=by
  have h:=multiple_reserve_capacity a b K ha hK hco
  have hKR:(0:ℝ)<K:=by exact_mod_cast hK
  have hT:=mul_le_mul_of_nonneg_left hcap hKR.le
  have ht:(K:ℝ)*(T:ℝ)<2:=lt_of_le_of_lt (hT.trans h) hlog
  have ht':(K:ℚ)*T<2:=by exact_mod_cast ht
  apply positive_one_grid_unit T K hK hgrid hpos
  apply (lt_div_iff₀ (by exact_mod_cast hK : (0:ℚ)<K)).mpr
  simpa [mul_comm] using ht'

/-- Concrete cofactor absorber from historical Egyptian-fraction
identity 1/2+1/3+1/6=1. Scaling supplies exactly one grid unit. -/
theorem one_unit_absorber_example (K:ℕ) (hK:0<K):
    gridMass (({2,3,6}:Finset ℕ).image (fun j=>K*j))=1/K:=by
  apply multiple_absorber_mass _ K hK
  decide +kernel
#print axioms multiple_reserve_one_unit_only
#print axioms one_unit_absorber_example
end Erdos287
