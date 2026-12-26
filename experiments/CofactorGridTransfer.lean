import SharedGridFamilyPeeling
open scoped BigOperators
namespace Erdos287

/-- Every signed high-row reciprocal contribution lies on its
    cofactor LCM grid after the cleared numerator is divisible by p. -/
theorem signed_cofactor_grid {I:Type*} (S:Finset I) (c:I→ℕ)
    (e:I→ℤ) (p C:ℕ) (hp:0<p) (hC:0<C)
    (hc:∀ i∈S,0<c i ∧ c i∣C)
    (hzero:(p:ℤ)∣∑ i∈S,e i*(C/c i:ℕ)) :
    (∑ i∈S,(e i:ℚ)/((p:ℚ)*c i)).den∣C := by
  obtain ⟨z,hz⟩ := hzero
  have hcleared : (∑ i∈S,(e i:ℚ)/((p:ℚ)*c i)) * ((p:ℚ)*C)=
      ((∑ i∈S,e i*(C/c i:ℕ):ℤ):ℚ) := by
    rw [Finset.sum_mul,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hpos,hd⟩ := hc i hi
    have heq : ((C/c i:ℕ):ℚ)*(c i:ℚ)=C := by exact_mod_cast Nat.div_mul_cancel hd
    rw [Int.cast_mul,Int.cast_natCast]
    field_simp
    linear_combination -(e i:ℚ)*heq
  rw [hz] at hcleared
  push_cast at hcleared
  have he : (∑ i∈S,(e i:ℚ)/((p:ℚ)*c i))=(z:ℚ)/C := by
    apply (eq_div_iff (by positivity)).2
    apply (mul_right_cancel₀ (show (p:ℚ)≠0 by positivity))
    nlinarith [hcleared]
  rw [he]
  have hd := Rat.den_dvd z (C:ℤ)
  simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp hd

#print axioms signed_cofactor_grid
end Erdos287
