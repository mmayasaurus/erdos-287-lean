import BlockPeeling28
import Mathlib.Tactic
open scoped BigOperators
namespace BlockPeeling28List
open BlockPeeling28
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def starts : List ℕ := List.ofFn switchStart
def fixed : List ℕ := ((List.range 394).map (·+49)).filter fun d =>
    !(starts.contains d || starts.contains (d-1))
def switches (x : Fin 28→Bool) : List ℕ :=
    List.ofFn (fun i=>if x i then switchStart i else switchStart i+1)
def unsorted (x : Fin 28→Bool) : List ℕ := fixed++switches x
def actual (x : Fin 28→Bool) : List ℕ := (unsorted x).mergeSort (·≤·)
theorem pair_coverage_fixture :
    ∀ d∈List.range 393, d+49∈fixed ∨ d+50∈fixed ∨ ∃ i : Fin 28,switchStart i=d+49 := by decide +kernel
theorem interval_coverage (x : Fin 28→Bool) (d : ℕ) (ha : 49≤d) (hb : d<442) :
    d∈actual x ∨ d+1∈actual x := by
  have hmem : d-49∈List.range 393 := List.mem_range.mpr (by omega)
  have h := pair_coverage_fixture (d-49) hmem
  have h1 : d-49+49=d := by omega
  have h2 : d-49+50=d+1 := by omega
  rw [h1,h2] at h
  have hm (v : ℕ) : v∈actual x ↔ v∈unsorted x := (List.mergeSort_perm _ _).mem_iff
  rw [hm,hm]
  rcases h with h|h|⟨i,hi⟩
  · exact Or.inl (List.mem_append_left _ h)
  · exact Or.inr (List.mem_append_left _ h)
  · by_cases hx : x i=true
    · exact Or.inl (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,by simp [hx,hi]⟩))
    · exact Or.inr (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,by simp [hx,hi]⟩))
theorem actual_mass (x : Fin 28→Bool) :
    ((actual x).map fun d : ℕ => (1:ℚ)/d).sum =
      (fixed.map fun d : ℕ => (1:ℚ)/d).sum +
        (∑ i : Fin 28, (1:ℚ)/(switchStart i+1))+
        ∑ i∈S0,if x i then a i else 0 := by
  have hp : (actual x).Perm (unsorted x) := List.mergeSort_perm _ _
  rw [(hp.map (fun d : ℕ => (1:ℚ)/d)).sum_eq]
  unfold unsorted switches
  rw [List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,add_assoc]
  have hS : S0=Finset.univ := by decide +kernel
  rw [hS,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Function.comp_apply]
  have h := actual_switch_weights i
  by_cases hx : x i=true
  · rw [if_pos hx,if_pos hx]
    linarith
  · simp [hx]
theorem actual_mass_injective : Function.Injective (fun x : Fin 28→Bool =>
    ((actual x).map fun d : ℕ => (1:ℚ)/d).sum) := by
  intro x y he
  dsimp only at he
  rw [actual_mass,actual_mass] at he
  apply exact_injective
  linarith
#print axioms interval_coverage
#print axioms actual_mass_injective
end BlockPeeling28List
