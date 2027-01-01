import XingPacketSingleCrossing
namespace Erdos287
open scoped BigOperators
open Polynomial
noncomputable section
def twoCrossA : Finset ℤ := {126,286,112,624}
def twoCrossB : Finset ℤ := {104,550,130,352}
def twoCrossMass (S:Finset ℤ) (L:ℚ):ℚ :=∑ x∈S,(1:ℚ)/(L+x)
/-- Two actual combined protected packets reverse ordering twice.
Even though every constituent two-term packet changes sign at most once,
the joint comparison can have more than one crossing. -/
theorem xing_actual_two_crossings :
    twoCrossMass twoCrossA 0 < twoCrossMass twoCrossB 0 ∧
    twoCrossMass twoCrossB 1 < twoCrossMass twoCrossA 1 ∧
    twoCrossMass twoCrossA 10000 < twoCrossMass twoCrossB 10000 := by
  norm_num [twoCrossMass,twoCrossA,twoCrossB,Finset.sum_insert]
#print axioms xing_actual_two_crossings
end
end Erdos287
