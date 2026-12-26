import PassingMaskNested
open scoped BigOperators
namespace Erdos287

/-- Exact residue menu in the genuine prime-11 row on [22,67].
    Index 0,1,2,3 denote 33,44,55,66; endpoint 22 contributes 6.
    The two passing choices are incomparable. -/
def passingElevenRow (mask : Finset (Fin 4)) : Prop :=
    (∑ i∈mask,([4,3,9,2]:List ℕ)[i.val]!)%11=5

instance (mask : Finset (Fin 4)) : Decidable (passingElevenRow mask) := by
  unfold passingElevenRow
  infer_instance

def rowA : Finset (Fin 4) := {0,1,2}
def rowB : Finset (Fin 4) := {1,3}

theorem eleven_row_menu :
    ∀ mask : Finset (Fin 4),passingElevenRow mask ↔ mask=rowA ∨ mask=rowB := by
  decide +kernel

theorem eleven_row_incomparable : ¬rowA⊆rowB ∧ ¬rowB⊆rowA := by decide +kernel

theorem eleven_row_no_monotone_step :
    ∀ S T : Finset (Fin 4), passingElevenRow S → passingElevenRow T →
      (S⊆T ∨ T⊆S)→S=T := by
  intro S T hS hT hcomp
  rcases (eleven_row_menu S).mp hS with h|h <;>
    rcases (eleven_row_menu T).mp hT with h'|h'
  · rw [h,h']
  · rw [h,h'] at hcomp
    exact (hcomp.elim eleven_row_incomparable.1 eleven_row_incomparable.2).elim
  · rw [h,h'] at hcomp
    exact (hcomp.elim eleven_row_incomparable.2 eleven_row_incomparable.1).elim
  · rw [h,h']

/-- The normalized residues are actual inverses of cofactors. -/
theorem eleven_row_inverse_data :
    (2*6:ℕ)%11=1 ∧ (3*4:ℕ)%11=1 ∧ (4*3:ℕ)%11=1 ∧
      (5*9:ℕ)%11=1 ∧ (6*2:ℕ)%11=1 := by decide +kernel

#print axioms eleven_row_menu
#print axioms eleven_row_no_monotone_step
#print axioms eleven_row_inverse_data
end Erdos287
