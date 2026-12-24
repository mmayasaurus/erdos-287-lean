module
public import PrimeRowScaled
@[expose] public section
open scoped BigOperators
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
local instance : Fact (Nat.Prime 307) := ⟨by norm_num⟩

def jointSites : Finset ℕ := Finset.Icc 197 211
def jointWeight (j : ℕ) : ℤ := ([-26,-122,19,45,141,2,126,8,-16,-4,-90,-63,46,-1,-17] : List ℤ)[j-197]?.getD 0

/-- All signed lifts in the 307-row are valid. -/
theorem joint_weight_valid (j : ℕ) (hj : j ∈ jointSites) :
    (jointWeight j : ZMod 307) = (97 : ZMod 307) / (j : ZMod 307) := by
  have hh : 197 ≤ j ∧ j ≤ 211 := Finset.mem_Icc.mp hj
  obtain ⟨hlo,hhi⟩ := hh
  interval_cases j <;> decide +kernel

/-- Bounds on sums under required inclusions and omissions, using
pointwise signed envelopes without enumerating subsets. -/
theorem signed_subset_envelope (P T F : Finset ℕ) (v : ℕ → ℤ)
    (hT : T ⊆ P) (hF : F ⊆ T) :
    (∑ i ∈ F, v i) + (∑ i ∈ P \ F, min 0 (v i)) ≤ ∑ i ∈ T, v i ∧
    ∑ i ∈ T, v i ≤ (∑ i ∈ F, v i) + ∑ i ∈ P \ F, max 0 (v i) := by
  classical
  have ht : T \ F ⊆ P \ F := fun i hi => Finset.mem_sdiff.mpr
    ⟨hT (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩
  have hs : (∑ i ∈ T \ F, v i) + (∑ i ∈ F, v i) = ∑ i ∈ T, v i :=
    Finset.sum_sdiff hF
  have hlo : ∑ i ∈ P \ F, min 0 (v i) ≤ ∑ i ∈ T \ F, v i := by
    calc
      _ ≤ ∑ i ∈ T \ F, min 0 (v i) :=
        Finset.sum_le_sum_of_subset_of_nonpos ht (fun i hi hni => min_le_left _ _)
      _ ≤ _ := Finset.sum_le_sum (fun i hi => min_le_right _ _)
  have hhi : ∑ i ∈ T \ F, v i ≤ ∑ i ∈ P \ F, max 0 (v i) := by
    calc
      _ ≤ ∑ i ∈ T \ F, max 0 (v i) := Finset.sum_le_sum (fun i hi => le_max_right _ _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg ht (fun i hi hni => le_max_left _ _)
  constructor <;> linarith

/-- A genuine four-literal conflict, despite eleven free cofactors. -/
theorem joint_row_conflict (T : Finset ℕ)
    (hT : T ⊆ jointSites) (h198 : 198 ∈ T)
    (h201 : 201 ∉ T) (h203 : 203 ∉ T) (h208 : 208 ∉ T) :
    ∑ j ∈ T, (1 : ZMod 307) / (j : ZMod 307) ≠ 0 := by
  let P := jointSites \ ({201,203,208} : Finset ℕ)
  have hsub : T ⊆ P := by
    intro j hj
    apply Finset.mem_sdiff.mpr
    refine ⟨hT hj,?_⟩
    simp
    exact ⟨fun h => h201 (h ▸ hj),fun h => h203 (h ▸ hj),fun h => h208 (h ▸ hj)⟩
  have he := signed_subset_envelope P T {198} jointWeight hsub (Finset.singleton_subset_iff.mpr h198)
  have hlo : (-276 : ℤ) ≤ ∑ j ∈ T, jointWeight j := by
    have hh : (∑ j ∈ ({198} : Finset ℕ), jointWeight j) +
      ∑ j ∈ P \ ({198} : Finset ℕ), min 0 (jointWeight j) = -276 := by decide +kernel
    rw [hh] at he
    exact he.1
  have hhi : ∑ j ∈ T, jointWeight j ≤ -2 := by
    have hh : (∑ j ∈ ({198} : Finset ℕ), jointWeight j) +
      ∑ j ∈ P \ ({198} : Finset ℕ), max 0 (jointWeight j) = -2 := by decide +kernel
    rw [hh] at he
    exact he.2
  exact scaled_signed_interval_excludes 307 T id jointWeight 97
    (fun j hj => joint_weight_valid j (hT hj)) (-276) (-2) (-1) hlo hhi
    (by decide) (by decide)
/-- Each of the three omitted-site requirements is essential
when 198 is selected; removing the inclusion permits the empty set. -/
theorem joint_row_minimal_witnesses :
    (∑ j ∈ ({197,198,199,201,204,205,206} : Finset ℕ), (1 : ZMod 307) / (j : ZMod 307)) = 0 ∧
    (∑ j ∈ ({198,203,206} : Finset ℕ), (1 : ZMod 307) / (j : ZMod 307)) = 0 ∧
    (∑ j ∈ ({197,198,202,204,205,207,208} : Finset ℕ), (1 : ZMod 307) / (j : ZMod 307)) = 0 := by decide +kernel
#print axioms joint_row_minimal_witnesses
#print axioms joint_weight_valid
#print axioms signed_subset_envelope
#print axioms joint_row_conflict
end Erdos287
