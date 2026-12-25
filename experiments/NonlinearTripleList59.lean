import NonlinearTriple59
import Mathlib.Tactic
open scoped BigOperators
namespace NonlinearTripleList59
open NonlinearTriple59
def switches (x : Fin 59→Bool) : List ℕ :=
    List.ofFn fun i : Fin 59=>if x i then start i else start i+1
def unsorted (x : Fin 59→Bool) : List ℕ := fixed++switches x
def actual (x : Fin 59→Bool) : List ℕ := (unsorted x).mergeSort (·≤·)
theorem actual_mass (x : Fin 59→Bool) :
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
theorem actual_exclusion (x : Fin 59→Bool) :
    ((actual x).map fun d : ℕ=>(1:ℚ)/(d:ℚ)).sum≠1 := by
  rw [actual_mass]
  exact exact_exclusion x
set_option maxHeartbeats 0 in
theorem interval_coverage (x : Fin 59→Bool) :
    ∀ d : ℕ,66≤d→d<303→d∈actual x ∨ d+1∈actual x := by
  intro d hlo hhi
  have hm (v : ℕ) : v∈actual x ↔ v∈unsorted x := by
    exact (List.mergeSort_perm _ _).mem_iff
  rw [hm,hm]
  unfold unsorted switches
  simp only [List.mem_append,List.mem_ofFn]
  interval_cases d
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
  · by_cases h : x 2=true
    · exact Or.inl (Or.inr ⟨2,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨2,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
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
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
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
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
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
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 17=true
    · exact Or.inl (Or.inr ⟨17,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨17,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 18=true
    · exact Or.inl (Or.inr ⟨18,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨18,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 19=true
    · exact Or.inl (Or.inr ⟨19,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨19,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 20=true
    · exact Or.inl (Or.inr ⟨20,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨20,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 21=true
    · exact Or.inl (Or.inr ⟨21,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨21,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 22=true
    · exact Or.inl (Or.inr ⟨22,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨22,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 23=true
    · exact Or.inl (Or.inr ⟨23,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨23,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 24=true
    · exact Or.inl (Or.inr ⟨24,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨24,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 25=true
    · exact Or.inl (Or.inr ⟨25,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨25,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 26=true
    · exact Or.inl (Or.inr ⟨26,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨26,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 27=true
    · exact Or.inl (Or.inr ⟨27,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨27,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 28=true
    · exact Or.inl (Or.inr ⟨28,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨28,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 29=true
    · exact Or.inl (Or.inr ⟨29,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨29,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 30=true
    · exact Or.inl (Or.inr ⟨30,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨30,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 31=true
    · exact Or.inl (Or.inr ⟨31,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨31,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 32=true
    · exact Or.inl (Or.inr ⟨32,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨32,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 33=true
    · exact Or.inl (Or.inr ⟨33,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨33,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 34=true
    · exact Or.inl (Or.inr ⟨34,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨34,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 35=true
    · exact Or.inl (Or.inr ⟨35,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨35,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 36=true
    · exact Or.inl (Or.inr ⟨36,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨36,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 37=true
    · exact Or.inl (Or.inr ⟨37,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨37,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 38=true
    · exact Or.inl (Or.inr ⟨38,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨38,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 39=true
    · exact Or.inl (Or.inr ⟨39,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨39,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 40=true
    · exact Or.inl (Or.inr ⟨40,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨40,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 41=true
    · exact Or.inl (Or.inr ⟨41,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨41,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 42=true
    · exact Or.inl (Or.inr ⟨42,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨42,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 43=true
    · exact Or.inl (Or.inr ⟨43,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨43,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 44=true
    · exact Or.inl (Or.inr ⟨44,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨44,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 45=true
    · exact Or.inl (Or.inr ⟨45,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨45,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 46=true
    · exact Or.inl (Or.inr ⟨46,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨46,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 47=true
    · exact Or.inl (Or.inr ⟨47,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨47,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 48=true
    · exact Or.inl (Or.inr ⟨48,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨48,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 49=true
    · exact Or.inl (Or.inr ⟨49,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨49,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 50=true
    · exact Or.inl (Or.inr ⟨50,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨50,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 51=true
    · exact Or.inl (Or.inr ⟨51,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨51,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 52=true
    · exact Or.inl (Or.inr ⟨52,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨52,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 53=true
    · exact Or.inl (Or.inr ⟨53,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨53,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 54=true
    · exact Or.inl (Or.inr ⟨54,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨54,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 55=true
    · exact Or.inl (Or.inr ⟨55,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨55,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 56=true
    · exact Or.inl (Or.inr ⟨56,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨56,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 57=true
    · exact Or.inl (Or.inr ⟨57,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨57,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · by_cases h : x 58=true
    · exact Or.inl (Or.inr ⟨58,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨58,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
#print axioms interval_coverage
#print axioms actual_exclusion
end NonlinearTripleList59
