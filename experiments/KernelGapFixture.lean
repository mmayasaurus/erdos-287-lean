import KernelMassGrid
open scoped BigOperators
namespace Erdos287

/-- Actual reciprocal switch weights on common denominator 5460.
Choosing equal numbers of switches forces a doubled lattice mesh. -/
def tripleWeights : Fin 3→ℤ := ![273,35,13]
theorem actual_triple_weights : ∀ i:Fin 3,
    (tripleWeights i:ℚ)/5460=(1:ℚ)/(![4,12,20]:Fin 3→ℚ) i-1/((![4,12,20]:Fin 3→ℚ) i+1) := by
  intro i
  fin_cases i <;> norm_num [tripleWeights]

theorem equal_count_triple_grid (x:Fin 3→ℤ) (h:∑ i,x i=0) :
    (2:ℤ)∣∑ i,tripleWeights i*x i := by
  exact fixed_count_mass_grid Finset.univ 2 13 tripleWeights x h (by
    intro i hi; fin_cases i <;> norm_num [tripleWeights])

/-- The modular row can sharpen the mesh further: in this concrete
three-variable example the numerator difference is divisible by
six, although the individual weight differences have gcd two. -/
theorem joint_count_residue_grid (x:Fin 2→ℤ) (z:ℤ)
    (h:(3:ℤ)∣z+∑ i,x i) :
    (6:ℤ)∣2*z+∑ i,(![8,14]:Fin 2→ℤ) i*x i := by
  apply kernel_mass_grid Finset.univ 3 6 2 0 z ![8,14] (fun _=>1) x _ (by decide) _
  · simpa using h
  · intro i hi
    fin_cases i <;> norm_num
#print axioms actual_triple_weights
#print axioms equal_count_triple_grid
#print axioms joint_count_residue_grid
end Erdos287
