import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.ModEq
open scoped BigOperators
namespace SparseResidueMenu

/-- A modular row depends only on those weights not divisible by its modulus. -/
theorem row_zero_filter {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι→ℕ)
    (p : ℕ) (x : ι→Bool) :
    (∑ i,if x i then w i else 0)%p =
    (∑ i ∈ Finset.univ.filter (fun i=>w i%p≠0),if x i then w i%p else 0)%p := by
  have ht : (∑ i,if x i then w i else 0)%p =
      (∑ i,if x i then w i%p else 0)%p := by
    apply Nat.ModEq.sum
    intro i hi
    unfold Nat.ModEq
    split_ifs <;> simp
  rw [ht]
  congr 1
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hni
  have hz : w i%p=0 := by
    by_contra h
    exact hni (Finset.mem_filter.mpr ⟨hi,h⟩)
  simp [hz]

/-- At most 2^r residues are reachable where r is the number of
nonzero positions in the row. -/
theorem row_menu_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι→ℕ) (p : ℕ) :
    (Finset.univ.image (fun x : ι→Bool => (∑ i,if x i then w i else 0)%p)).card ≤
    2^((Finset.univ.filter fun i=>w i%p≠0).card) := by
  classical
  let S := Finset.univ.filter fun i=>w i%p≠0
  let F := fun x : S→Bool => (∑ i : S,if x i then w i%p else 0)%p
  have hsub : (Finset.univ.image (fun x : ι→Bool => (∑ i,if x i then w i else 0)%p)) ⊆
      Finset.univ.image F := by
    intro r hr
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hr
    apply Finset.mem_image.mpr
    refine ⟨fun i=>x i,Finset.mem_univ _,?_⟩
    rw [row_zero_filter]
    unfold F
    congr 1
    exact Finset.sum_attach S (fun i=>if x i then w i%p else 0)
  calc
    _ ≤ (Finset.univ.image F).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (S→Bool)).card := Finset.card_image_le
    _ = _ := by
      rw [Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]

#print axioms row_zero_filter
#print axioms row_menu_card
end SparseResidueMenu
