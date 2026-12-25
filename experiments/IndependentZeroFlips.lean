import PrimitiveSignedRow
import Mathlib.Tactic
open scoped BigOperators
/-! Independently flippable zero-sum blocks give a large menu of exact row
solutions. This applies to positional signed changes, not just their values. -/
section
variable {I G R : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]
  [Fintype R] [DecidableEq R] [DecidableEq G]
def flipBlocks (B : R → Finset I) (S : Finset R) : Finset I := S.biUnion B
theorem flipBlocks_injective (B : R → Finset I)
    (hn : ∀ r, (B r).Nonempty)
    (hd : ∀ r s, r ≠ s → Disjoint (B r) (B s)) :
    Function.Injective (flipBlocks B) := by
  intro S T h
  ext r
  constructor <;> intro hr
  · obtain ⟨i,hi⟩ := hn r
    have hm : i ∈ flipBlocks B S := Finset.mem_biUnion.mpr ⟨r,hr,hi⟩
    rw [h] at hm
    obtain ⟨s,hs,hsi⟩ := Finset.mem_biUnion.mp hm
    have hrs : r=s := by
      by_contra hne
      exact Finset.disjoint_left.mp (hd r s hne) hi hsi
    exact hrs ▸ hs
  · obtain ⟨i,hi⟩ := hn r
    have hm : i ∈ flipBlocks B T := Finset.mem_biUnion.mpr ⟨r,hr,hi⟩
    rw [←h] at hm
    obtain ⟨s,hs,hsi⟩ := Finset.mem_biUnion.mp hm
    have hrs : r=s := by
      by_contra hne
      exact Finset.disjoint_left.mp (hd r s hne) hi hsi
    exact hrs ▸ hs
theorem flipMask_injective (x : I→Bool) : Function.Injective (flipMask x) := by
  intro S T h
  ext i
  have hh := congrFun h i
  by_cases hs : i∈S <;> by_cases ht : i∈T <;> simp_all [flipMask] <;> cases hx : x i <;> simp_all
theorem independent_zero_flips (w : I→G) (x : I→Bool) (B : R→Finset I)
    (hn : ∀ r, (B r).Nonempty)
    (hd : ∀ r s, r ≠ s → Disjoint (B r) (B s))
    (hz : ∀ r, ∑ i∈B r,signedWeight w x i=0) :
    2 ^ Fintype.card R ≤ Fintype.card {y : I→Bool // maskMass w y=maskMass w x} := by
  classical
  let f : Finset R → {y : I→Bool // maskMass w y=maskMass w x} := fun S =>
    ⟨flipMask x (flipBlocks B S), by
      have hpair : (↑S : Set R).PairwiseDisjoint B := by
        intro r hr s hs hne
        exact hd r s hne
      have he := signed_flip_change w x (flipBlocks B S)
      rw [flipBlocks,Finset.sum_biUnion hpair] at he
      simp [hz] at he
      exact (sub_eq_zero.mp he).symm⟩
  have hi : Function.Injective f := by
    intro S T h
    exact flipBlocks_injective B hn hd (flipMask_injective x (congrArg Subtype.val h))
  simpa using Fintype.card_le_of_injective f hi
#print axioms independent_zero_flips
end

section
variable {I G R : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]
  [DecidableEq R]
theorem disjoint_flip_mass (w : I→G) (x : I→Bool) (B : R→Finset I) (S : Finset R)
    (hd : ∀ r∈S,∀ s∈S,r≠s → Disjoint (B r) (B s)) :
    maskMass w (flipMask x (flipBlocks B S)) =
      maskMass w x - ∑ r∈S, ∑ i∈B r,signedWeight w x i := by
  have hpair : (↑S : Set R).PairwiseDisjoint B := by
    intro r hr s hs hne
    exact hd r hr s hs hne
  have he := signed_flip_change w x (flipBlocks B S)
  rw [flipBlocks, Finset.sum_biUnion hpair] at he
  rw [←he,sub_sub_cancel]
  rfl
#print axioms disjoint_flip_mass
end
