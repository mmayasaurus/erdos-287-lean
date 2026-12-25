import BlockPeeling22
import Mathlib.Tactic
open scoped BigOperators
namespace BlockPeeling22List
open BlockPeeling22
def switches (x : Fin 22→Bool) : List ℕ :=
    List.ofFn fun i : Fin 22=>if x i then start i else start i+1
def unsorted (x : Fin 22→Bool) : List ℕ := fixed++switches x
def actual (x : Fin 22→Bool) : List ℕ := (unsorted x).mergeSort (·≤·)
theorem actual_mass (x : Fin 22→Bool) :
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
theorem actual_exclusion (x : Fin 22→Bool) :
    ((actual x).map fun d : ℕ=>(1:ℚ)/(d:ℚ)).sum≠1 := by
  rw [actual_mass]
  exact exact_exclusion x
set_option maxHeartbeats 0 in
theorem interval_coverage (x : Fin 22→Bool) :
    ∀ d : ℕ,24≤d→d<107→d∈actual x ∨ d+1∈actual x := by
  intro d hlo hhi
  have hm (v : ℕ) : v∈actual x ↔ v∈unsorted x := by
    exact (List.mergeSort_perm _ _).mem_iff
  rw [hm,hm]
  unfold unsorted switches
  simp only [List.mem_append,List.mem_ofFn]
  interval_cases d
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 0=true
    · exact Or.inl (Or.inr ⟨0,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨0,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 1=true
    · exact Or.inl (Or.inr ⟨1,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨1,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 2=true
    · exact Or.inl (Or.inr ⟨2,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨2,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 3=true
    · exact Or.inl (Or.inr ⟨3,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨3,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 4=true
    · exact Or.inl (Or.inr ⟨4,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨4,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 5=true
    · exact Or.inl (Or.inr ⟨5,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨5,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 6=true
    · exact Or.inl (Or.inr ⟨6,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨6,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 7=true
    · exact Or.inl (Or.inr ⟨7,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨7,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 8=true
    · exact Or.inl (Or.inr ⟨8,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨8,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 9=true
    · exact Or.inl (Or.inr ⟨9,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨9,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 10=true
    · exact Or.inl (Or.inr ⟨10,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨10,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 11=true
    · exact Or.inl (Or.inr ⟨11,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨11,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 12=true
    · exact Or.inl (Or.inr ⟨12,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨12,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 13=true
    · exact Or.inl (Or.inr ⟨13,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨13,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 14=true
    · exact Or.inl (Or.inr ⟨14,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨14,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 15=true
    · exact Or.inl (Or.inr ⟨15,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨15,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 16=true
    · exact Or.inl (Or.inr ⟨16,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨16,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 17=true
    · exact Or.inl (Or.inr ⟨17,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨17,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 18=true
    · exact Or.inl (Or.inr ⟨18,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨18,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 19=true
    · exact Or.inl (Or.inr ⟨19,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨19,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 20=true
    · exact Or.inl (Or.inr ⟨20,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨20,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 21=true
    · exact Or.inl (Or.inr ⟨21,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨21,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
#print axioms actual_exclusion
#print axioms interval_coverage
end BlockPeeling22List
