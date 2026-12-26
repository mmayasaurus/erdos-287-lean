import ResidueRunLabels
namespace ConditionedHoles
/-- A real cleared reciprocal row: at allowed sites 11,12,13,
modulo 3 with common multiple 1716, weights at the two endpoints
are zero while the middle site is nonzero. One-hole masks have the
same residue and different components. -/
def rowSites (i : ℕ) := 11+i
def reciprocalWeight (i : ℕ) : ZMod 3 := (1716 / rowSites i : ℕ)
theorem reciprocal_row_weights : reciprocalWeight 0=0 ∧ reciprocalWeight 1=2 ∧ reciprocalWeight 2=0 := by decide +kernel
theorem reciprocal_row_disconnected :
    feasible rowSites 3 1 exL ∧ feasible rowSites 3 1 exR ∧
    rowWeight reciprocalWeight exL=rowWeight reciprocalWeight exR ∧
    ¬Relation.ReflTransGen (residueSlide rowSites 3 reciprocalWeight) exL exR := by
  have hL : feasible rowSites 3 1 exL := by
    constructor
    · intro i; simp [exL]
    · intro i j h; have := i.isLt; have := j.isLt; omega
  have hR : feasible rowSites 3 1 exR := by
    constructor
    · intro i; simp [exR]
    · intro i j h; have := i.isLt; have := j.isLt; omega
  refine ⟨hL,hR,by decide +kernel,?_⟩
  intro hp
  have hh := (canonical_residue_components rowSites 3 1 (by intro i j h; simp [rowSites]; omega) reciprocalWeight exL exR hL hR).mp hp
  exact (show runLabel reciprocalWeight 0≠runLabel reciprocalWeight 2 by decide +kernel) (hh 0)
#print axioms reciprocal_row_disconnected
end ConditionedHoles
