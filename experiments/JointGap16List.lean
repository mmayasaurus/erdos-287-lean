import JointGap16
import IntervalFamilyBridge
open scoped BigOperators
namespace JointGap16List
open JointGap16
def switches (x : Fin 16→Bool) : List ℕ :=
    List.ofFn fun i : Fin 16=>if x i then start i else start i+1
def actual (x : Fin 16→Bool) : List ℕ := (fixed++switches x).mergeSort (·≤·)
theorem actual_mass (x : Fin 16→Bool) :
    ((actual x).map fun d : ℕ=>(1:ℚ)/(d:ℚ)).sum=termSum x := by
  have hp : (actual x).Perm (fixed++switches x) := List.mergeSort_perm _ _
  rw [(hp.map (fun d : ℕ=>(1:ℚ)/(d:ℚ))).sum_eq]
  unfold switches termSum
  rw [List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Function.comp_apply]
  split_ifs <;> rfl
theorem actual_mem (x : Fin 16→Bool) (n : ℕ) :
    n∈actual x ↔ selected x n := by
  have hp : (actual x).Perm (fixed++switches x) := List.mergeSort_perm _ _
  rw [hp.mem_iff]
  simp only [List.mem_append,switches,List.mem_ofFn,selected]
  constructor <;> rintro (h|⟨i,h⟩)
  · exact Or.inl h
  · exact Or.inr ⟨i,h.symm⟩
  · exact Or.inl h
  · exact Or.inr ⟨i,h.symm⟩
theorem actual_endpoints (x : Fin 16→Bool) : 13∈actual x ∧ 59∈actual x := by
  rw [actual_mem,actual_mem]
  exact ⟨Or.inl (by decide),Or.inl (by decide)⟩
theorem actual_exclusion (x : Fin 16→Bool) (hg : Erdos287.smallGaps (actual x)) :
    ((actual x).map fun d : ℕ=>(1:ℚ)/(d:ℚ)).sum≠1 := by
  rw [actual_mass]
  apply gap_exclusion
  intro n hl hh
  obtain ⟨ha,hb⟩ := actual_endpoints x
  have he := Erdos287.interior_pair_present (actual x) n hg ⟨13,ha,hl⟩ ⟨59,hb,by omega⟩
  simpa only [actual_mem] using he
#print axioms actual_exclusion
end JointGap16List
