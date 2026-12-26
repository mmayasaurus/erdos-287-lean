import ResidueRunComponents
open scoped BigOperators
namespace ConditionedHoles
/-- Canonical run label: count weight changes up to the site. -/
def runLabel {G : Type*} [DecidableEq G] (w : ℕ→G) : ℕ→ℕ
  | 0 => 0
  | k+1 => runLabel w k + if w k=w (k+1) then 0 else 1

theorem runLabel_mono {G : Type*} [DecidableEq G] (w : ℕ→G) :
    Monotone (runLabel w) := by
  apply monotone_nat_of_le_succ
  intro k
  simp [runLabel]

theorem runLabel_adjacent {G : Type*} [DecidableEq G] (w : ℕ→G) :
    ∀ k,0 < k → (w (k-1)=w k ↔ runLabel w (k-1)=runLabel w k) := by
  intro k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  simp [runLabel,Nat.succ_sub_one]

theorem canonical_residue_components {G : Type*} [AddCommGroup G] [DecidableEq G]
    (v : ℕ→ℕ) (N h : ℕ) (hv : StrictMono v) (w : ℕ→G)
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y) :
    Relation.ReflTransGen (residueSlide v N w) x y ↔ ∀ i,runLabel w (x i)=runLabel w (y i) :=
  residue_components v N h hv w (runLabel w) (runLabel_mono w) (runLabel_adjacent w) x y hx hy
#print axioms canonical_residue_components

/-- Same total residue does not imply connectivity, despite fixed
cardinality and gap validity. Here the zero sites surround a nonzero
carrier. -/
def exampleWeight (n : ℕ) : ZMod 3 := if n=1 then 1 else 0
def exL : Fin 1→ℕ := fun _=>0
def exR : Fin 1→ℕ := fun _=>2
theorem disconnected_fiber :
    feasible (fun n=>n+10) 3 1 exL ∧ feasible (fun n=>n+10) 3 1 exR ∧
    rowWeight exampleWeight exL=rowWeight exampleWeight exR ∧
    ¬Relation.ReflTransGen (residueSlide (fun n=>n+10) 3 exampleWeight) exL exR := by
  have hL : feasible (fun n=>n+10) 3 1 exL := by
    constructor
    · intro i; simp [exL,exR]
    · intro i j h; have := i.isLt; have := j.isLt; omega
  have hR : feasible (fun n=>n+10) 3 1 exR := by
    constructor
    · intro i; simp [exL,exR]
    · intro i j h; have := i.isLt; have := j.isLt; omega
  refine ⟨hL,hR,by decide +kernel,?_⟩
  intro hp
  have hh := (canonical_residue_components (fun n=>n+10) 3 1 (by intro i j h; change i+10<j+10; omega) exampleWeight exL exR hL hR).mp hp
  have he := hh 0
  exact (show runLabel exampleWeight 0≠runLabel exampleWeight 2 by decide +kernel) he
#print axioms disconnected_fiber
end ConditionedHoles
