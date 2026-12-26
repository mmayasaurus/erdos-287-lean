import FrozenVariableMass
open scoped BigOperators
namespace FrozenVariableExample
def D : ℕ := (Finset.Icc 1 200).lcm id
def F : Finset ℕ := {81,98,125,128,147,162,196}
def H : Finset ℕ := (Finset.Ioo 50 200).filter (fun n=>n%2=1)
theorem product210_near :
    ∃ C : Finset ℕ,C⊆Finset.Icc 50 200 ∧ gapSafe C 50 200 ∧
      (∑ n∈C,(D/n:ℕ))%210=D%210 ∧
      0≤1-(∑ n∈C,(1:ℚ)/n) ∧ 1-(∑ n∈C,(1:ℚ)/n)≤1/50 := by
  apply GreedyPrefixPack.frozen_product_target_near 50 200 D 210 F H 1
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms product210_near
end FrozenVariableExample
