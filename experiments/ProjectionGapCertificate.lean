import ActualProjectionList
import Mathlib.Tactic
open scoped BigOperators
namespace ProjectionGapCertificate
open ProjectionOnly18 ActualProjectionList

/-- Pointwise membership certificate: every consecutive pair between
20 and 84 has at least one selected member. -/
theorem interval_coverage (x : Fin 18→Bool) :
    ∀ d : ℕ,20≤d→d<84→d∈actual x ∨ d+1∈actual x := by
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
  · by_cases h : x 11=true
    · exact Or.inl (Or.inr ⟨11,by simp only [h,ite_true]; decide⟩)
    · exact Or.inr (Or.inr ⟨11,by simp only [h,ite_false]; decide⟩)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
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
  · exact Or.inl (Or.inl (by decide))
  · exact Or.inl (Or.inl (by decide))
#print axioms interval_coverage
end ProjectionGapCertificate
