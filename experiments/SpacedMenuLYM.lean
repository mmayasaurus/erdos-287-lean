import ResidueMenuSpacing
import Mathlib.Combinatorics.SetFamily.LYM
open scoped BigOperators
section
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]
/-- Every rank window shorter than a minimum nonempty zero sum is an antichain. -/
theorem residue_rank_window_antichain (w : I→G) (h lo : ℕ)
    (F : Finset (Finset I)) (T : G)
    (ht : ∀ A∈F, ∑ i∈A,w i=T)
    (hz : ∀ S : Finset I,S.Nonempty → (∑ i∈S,w i)=0 → h≤S.card) :
    IsAntichain (· ⊆ ·) (↑(F.filter fun A => lo≤A.card ∧ A.card<lo+h) : Set (Finset I)) := by
  intro A ha B hb hn hsub
  have ha' := Finset.mem_filter.mp (show A∈F.filter _ from ha)
  have hb' := Finset.mem_filter.mp (show B∈F.filter _ from hb)
  have hlt : A⊂B := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hn⟩
  have hk := nested_residue_gap w h A B hlt ((ht A ha'.1).trans (ht B hb'.1).symm) hz
  omega
theorem residue_rank_window_LYM (w : I→G) (h lo : ℕ)
    (F : Finset (Finset I)) (T : G)
    (ht : ∀ A∈F, ∑ i∈A,w i=T)
    (hz : ∀ S : Finset I,S.Nonempty → (∑ i∈S,w i)=0 → h≤S.card) :
    ∑ A∈F.filter (fun A => lo≤A.card ∧ A.card<lo+h),
      ((Fintype.card I).choose A.card : ℚ)⁻¹ ≤ 1 := by
  exact Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose
    (residue_rank_window_antichain w h lo F T ht hz)
#print axioms residue_rank_window_LYM
end

/-- Deterministic weighted rank-window dual certificate: no probabilistic chain argument. -/
theorem window_dual_bound {J K : Type*} [Fintype J] [Fintype K]
    (f w : J → ℚ) (d : K → ℚ) (R : J→K→Prop) [DecidableRel R]
    (hf : ∀ j,0≤f j) (hd : ∀ k,0≤d k)
    (hw : ∀ j,w j≤∑ k,if R j k then d k else 0)
    (hwin : ∀ k,(∑ j,if R j k then f j else 0)≤1) :
    ∑ j,w j*f j ≤ ∑ k,d k := by
  calc
    _ ≤ ∑ j,(∑ k,if R j k then d k else 0)*f j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw j) (hf j)
    _ = ∑ j,∑ k,if R j k then d k*f j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      split <;> simp_all
    _ = ∑ k,∑ j,if R j k then d k*f j else 0 := Finset.sum_comm
    _ = ∑ k,d k*(∑ j,if R j k then f j else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      split <;> simp_all
    _ ≤ ∑ k,d k := by
      apply Finset.sum_le_sum
      intro k hk
      simpa using mul_le_mul_of_nonneg_left (hwin k) (hd k)
#print axioms window_dual_bound
