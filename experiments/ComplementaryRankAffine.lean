import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
/-- A menu value can be ruled out using the affine lattice of all OTHER
coordinates, even if the global lattice is compatible with the target. -/
theorem complementary_rank_filter {I:Type*} [Fintype I] [DecidableEq I]
    (x r:I→ℕ) (w:ℕ→ℤ) (i:I) (G H:ℤ)
    (hm:∑ j,w (x j)=H)
    (hstep:∀ j≠i,G∣w (x j)-w (r j)):
    G∣H-w (x i)-∑ j∈Finset.univ.erase i,w (r j) := by
  have hsum:G∣∑ j∈Finset.univ.erase i,(w (x j)-w (r j)):=
    Finset.dvd_sum (fun j hj=>hstep j (Finset.mem_erase.mp hj).1)
  rw [Finset.sum_sub_distrib] at hsum
  have hpart:=Finset.sum_erase_add (s:=Finset.univ) (f:=fun j=>w (x j)) (Finset.mem_univ i)
  rw [hm] at hpart
  have he:H-w (x i)=∑ j∈Finset.univ.erase i,w (x j):=by linarith
  rw [he]
  exact hsum
/-- Local filtering is sound for arbitrary finite menus, reference
values, and a separately certified complement modulus. -/
theorem complementary_menu_sound {I:Type*} [Fintype I] [DecidableEq I]
    (X:I→Finset ℕ) (x r:I→ℕ) (w:ℕ→ℤ) (i:I) (G H:ℤ)
    (hx:∀ j,x j∈X j) (hm:∑ j,w (x j)=H)
    (hstep:∀ j≠i,∀ d∈X j,G∣w d-w (r j)):
    x i∈(X i).filter (fun d=>G∣H-w d-∑ j∈Finset.univ.erase i,w (r j)) := by
  exact Finset.mem_filter.mpr ⟨hx i,complementary_rank_filter x r w i G H hm (fun j hj=>hstep j hj (x j) (hx j))⟩
#print axioms complementary_rank_filter
#print axioms complementary_menu_sound
end Erdos287

