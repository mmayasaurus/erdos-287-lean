import BlockCascade114
import Mathlib.Tactic
open scoped BigOperators
namespace BlockCascade114List
open BlockCascade114
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def switches (x : Fin 114→Bool) : List ℕ :=
    List.ofFn fun i : Fin 114=>if x i then start i else start i+1
def unsorted (x : Fin 114→Bool) : List ℕ := fixed++switches x
def actual (x : Fin 114→Bool) : List ℕ := (unsorted x).mergeSort (·≤·)
theorem actual_mass (x : Fin 114→Bool) :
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
theorem actual_exclusion (x : Fin 114→Bool) :
    ((actual x).map fun d : ℕ=>(1:ℚ)/(d:ℚ)).sum≠1 := by
  rw [actual_mass]
  exact exact_exclusion x
theorem pair_coverage_fixture : ∀ d∈List.range 490,
    d+133∈fixed ∨ d+134∈fixed ∨ ∃ i : Fin 114,start i=d+133 := by decide +kernel
theorem interval_coverage (x : Fin 114→Bool) (d : ℕ) (ha : 133≤d) (hb : d<623) :
    d∈actual x ∨ d+1∈actual x := by
  have hmem : d-133∈List.range 490 := List.mem_range.mpr (by omega)
  have h := pair_coverage_fixture (d-133) hmem
  have h1 : d-133+133=d := by omega
  have h2 : d-133+134=d+1 := by omega
  rw [h1,h2] at h
  have hm (v : ℕ) : v∈actual x ↔ v∈unsorted x := (List.mergeSort_perm _ _).mem_iff
  rw [hm,hm]
  rcases h with h|h|⟨i,hi⟩
  · exact Or.inl (List.mem_append_left _ h)
  · exact Or.inr (List.mem_append_left _ h)
  · by_cases hx : x i=true
    · exact Or.inl (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,by simp [hx,hi]⟩))
    · exact Or.inr (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,by simp [hx,hi]⟩))
#print axioms actual_exclusion
#print axioms interval_coverage
end BlockCascade114List
