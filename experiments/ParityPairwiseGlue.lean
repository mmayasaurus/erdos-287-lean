import OddParityCycle34
import SharedProjection
open scoped BigOperators
namespace ParityPairwiseGlue
open OddParityCycle34
/-- The concrete rows share two coordinates in two of the pairs,
not merely the one highlighted by the odd-cycle equations.
The exact witnesses nevertheless agree on every overlap. -/
theorem pairwise_exact_glue27_121 :
    ∃ x : Fin 9→Bool,∃ y : Fin 5→Bool,row27 x=16 ∧ row121 y=99 ∧
      ∀ i j,idx27 i=idx121 j→x i=y j := by decide +kernel
theorem pairwise_exact_glue27_17 :
    ∃ x : Fin 9→Bool,∃ y : Fin 3→Bool,row27 x=16 ∧ row17 y=16 ∧
      ∀ i j,idx27 i=idx17 j→x i=y j := by decide +kernel
theorem pairwise_exact_glue121_17 :
    ∃ x : Fin 5→Bool,∃ y : Fin 3→Bool,row121 x=99 ∧ row17 y=16 ∧
      ∀ i j,idx121 i=idx17 j→x i=y j := by decide +kernel
#print axioms pairwise_exact_glue27_121
#print axioms pairwise_exact_glue27_17
#print axioms pairwise_exact_glue121_17
end ParityPairwiseGlue
