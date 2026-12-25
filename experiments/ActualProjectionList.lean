import ProjectionOnly18
import Mathlib.Tactic
open scoped BigOperators
namespace ActualProjectionList
open ProjectionOnly18
/-- The actual sorted list obtained by appending the fixed sites
and exactly one of each adjacent pair. -/
def switches (x : Fin 18→Bool) : List ℕ :=
    List.ofFn fun i : Fin 18=>if x i then start i else start i+1
def unsorted (x : Fin 18→Bool) : List ℕ := fixed++switches x
def actual (x : Fin 18→Bool) : List ℕ := (unsorted x).mergeSort (·≤·)

theorem actual_mass (x : Fin 18→Bool) :
    ((actual x).map fun d : ℕ=>(1:ℚ)/(d:ℚ)).sum=termSum x := by
  have hp : (actual x).Perm (unsorted x) := List.mergeSort_perm _ _
  rw [(hp.map (fun d : ℕ=>(1:ℚ)/(d:ℚ))).sum_eq]
  unfold unsorted switches termSum
  rw [List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Function.comp_apply]
  split_ifs <;> rfl

theorem actual_exclusion (x : Fin 18→Bool) :
    ((actual x).map fun d : ℕ=>(1:ℚ)/(d:ℚ)).sum≠1 := by
  rw [actual_mass]
  exact exact_exclusion x

#print axioms actual_exclusion
end ActualProjectionList
