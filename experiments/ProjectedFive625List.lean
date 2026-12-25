import ProjectedFive625
import IntervalFamilyBridge
open scoped BigOperators
namespace ProjectedFive625
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ordered (x : Fin 10→Bool) : List ℕ :=
    (List.range' 219 407).filter (fun n=>decide (n∉[238,248,253,286,289,304,322,338,341,361,507,529,578] ∧
      (∀ i : Fin 10,n=site i → x i=true)))
def optional (x : Fin 10→Bool) : List ℕ :=
    (List.ofFn fun i : Fin 10=>if x i then [site i] else []).flatten
def unsorted (x : Fin 10→Bool) : List ℕ := fixed++optional x
theorem site_injective : Function.Injective site := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [site] at hij ⊢
theorem optional_mem (x : Fin 10→Bool) (n : ℕ) :
    n∈optional x ↔ ∃ i : Fin 10,n=site i ∧ x i=true := by
  unfold optional
  simp only [List.mem_flatten,List.mem_ofFn]
  constructor
  · rintro ⟨l,⟨i,hi⟩,hm⟩
    subst l
    by_cases hx : x i=true
    · exact ⟨i,by simpa [hx] using hm,hx⟩
    · simp [hx] at hm
  · rintro ⟨i,hi,hx⟩
    exact ⟨_,⟨i,rfl⟩,by simp [hx,hi]⟩
theorem optional_mass (x : Fin 10→Bool) :
    (optional x |>.map (fun d : ℕ=>(1:ℚ)/d)).sum = ∑ i : Fin 10,if x i then (1:ℚ)/(site i:ℕ) else 0 := by
  unfold optional
  rw [List.map_flatten,List.sum_flatten,List.map_map,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Function.comp_apply]
  split_ifs <;> simp
theorem actual_mass (x : Fin 10→Bool) : ((unsorted x).map fun d : ℕ=>(1:ℚ)/d).sum=termSum x := by
  unfold unsorted termSum
  rw [List.map_append,List.sum_append,optional_mass]
  rfl
def actual (x : Fin 10→Bool) : List ℕ := (unsorted x).mergeSort (·≤·)
theorem sorted_exclusion (x : Fin 10→Bool) : ((actual x).map fun d : ℕ=>(1:ℚ)/d).sum≠1 := by
  have hp : (actual x).Perm (unsorted x) := List.mergeSort_perm _ _
  rw [(hp.map (fun d : ℕ=>(1:ℚ)/d)).sum_eq,actual_mass]
  exact exact_exclusion x
#print axioms sorted_exclusion
end ProjectedFive625
