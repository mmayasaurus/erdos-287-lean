import HighCycleResidual
import Mathlib.Tactic
namespace HighCycleGap
open HighCycleData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def selected (x : ℕ→Bool) : List ℕ :=
    fixed ++ (starts.map fun d => if x d then d else d+1)
theorem pair_coverage_fixture :
    ∀ d ∈ List.range 276, (d+75)∈fixed ∨ (d+76)∈fixed ∨ (d+75)∈starts := by decide +kernel
theorem every_choice_gap_coverage (x : ℕ→Bool) (d : ℕ)
    (ha : 75≤d) (hb : d<351) : d∈selected x ∨ d+1∈selected x := by
  have hmem : d-75 ∈ List.range 276 := List.mem_range.mpr (by omega)
  have h := pair_coverage_fixture (d-75) hmem
  have he : d-75+75=d := by omega
  have he' : d-75+76=d+1 := by omega
  rw [he,he'] at h
  rcases h with h|h|h
  · exact Or.inl (List.mem_append_left _ h)
  · exact Or.inr (List.mem_append_left _ h)
  · by_cases hx : x d = true
    · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨d,h,by simp [hx]⟩))
    · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨d,h,by simp [hx]⟩))
#print axioms every_choice_gap_coverage
theorem actual_mass (x : ℕ→Bool) :
    (D:ℚ)*((selected x).map fun d : ℕ => (1:ℚ)/d).sum =
      (base:ℚ) + ((starts.map fun d => if x d then ((D/d-D/(d+1):ℕ):ℚ) else 0).sum) := by
  have hfix : ∀ d∈fixed, (D:ℚ)*((1:ℚ)/d)=((D/d:ℕ):ℚ) := by
    intro d hd
    have hdv := HighCycleResidual.weights_exact.2.2.1 d hd
    have hp : 0<d := by
      have hh : ∀ v∈fixed,0<v := by decide +kernel
      exact hh d hd
    have he : ((D/d:ℕ):ℚ)*(d:ℚ)=(D:ℚ) := by exact_mod_cast Nat.div_mul_cancel hdv
    field_simp
    linarith
  have hstart : ∀ d∈starts, (D:ℚ)*((1:ℚ)/(if x d then d else d+1)) =
    ((D/(d+1):ℕ):ℚ) + (if x d then ((D/d-D/(d+1):ℕ):ℚ) else 0) := by
    intro d hd
    obtain ⟨hdv,hdv'⟩ := HighCycleResidual.weights_exact.2.2.2.1 d hd
    have hp : 0<d := by
      have hh : ∀ v∈starts,0<v := by decide +kernel
      exact hh d hd
    have hm : D/(d+1)≤D/d := Nat.div_le_div_left (by omega) hp
    have hD : ((D/d:ℕ):ℚ)*(d:ℚ)=(D:ℚ) := by exact_mod_cast Nat.div_mul_cancel hdv
    have hD' : ((D/(d+1):ℕ):ℚ)*((d+1:ℕ):ℚ)=(D:ℚ) := by exact_mod_cast Nat.div_mul_cancel hdv'
    have hq : (D:ℚ)*((1:ℚ)/d)=((D/d:ℕ):ℚ) := by
      field_simp
      linarith
    have hq' : (D:ℚ)*((1:ℚ)/(d+1:ℕ))=((D/(d+1):ℕ):ℚ) := by
      field_simp
      linarith
    by_cases hx : x d=true
    · rw [if_pos hx,if_pos hx,hq,Nat.cast_sub hm]
      ring
    · rw [if_neg hx,if_neg hx,hq']
      ring
  unfold selected
  rw [List.map_append,List.sum_append,mul_add]
  simp only [List.map_map,Function.comp_apply]
  rw [←List.sum_map_mul_left,←List.sum_map_mul_left]
  simp only [Function.comp_apply]
  rw [List.map_congr_left hfix,List.map_congr_left hstart]
  rw [List.sum_map_add]
  have hbase : (base:ℚ) =
      (fixed.map (fun d=>((D/d:ℕ):ℚ))).sum+(starts.map (fun d=>((D/(d+1):ℕ):ℚ))).sum := by
    have hc (L : List ℕ) (f : ℕ→ℕ) : ((L.map f).sum:ℚ) = (L.map fun d => (f d:ℚ)).sum := by
      induction L with
      | nil => simp
      | cons d L ih => simp [Nat.cast_add,ih]
    rw [HighCycleResidual.weights_exact.2.1,Nat.cast_add,hc,hc]
  rw [hbase]
  ring
#print axioms actual_mass
end HighCycleGap
