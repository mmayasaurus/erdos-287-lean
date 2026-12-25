import Mathlib.Tactic
/-! Exact composition of binary interfaces. A cycle is feasible iff
its composed relation contains a diagonal entry. -/
def Rel2 := Bool → Bool → Bool
def compose2 (R S : Rel2) : Rel2 := fun x z =>
    (R x false && S false z) || (R x true && S true z)
def identity2 : Rel2 := fun x y => x == y
def flip2 : Rel2 := fun x y => Bool.xor x y
def path2 : List Rel2 → Rel2
  | [] => identity2
  | R::rs => compose2 R (path2 rs)
def pathWitness : List Rel2 → Bool → Bool → Prop
  | [], x, y => x=y
  | R::rs,x,y => ∃ z, R x z = true ∧ pathWitness rs z y
theorem path2_exact (rs : List Rel2) (x y : Bool) :
    path2 rs x y = true ↔ pathWitness rs x y := by
  induction rs generalizing x y with
  | nil => simp [path2,identity2,pathWitness]
  | cons R rs ih =>
    simp only [path2,compose2,pathWitness,Bool.or_eq_true,Bool.and_eq_true,ih]
    constructor
    · rintro (h|h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    · rintro ⟨z,h⟩
      cases z
      · exact Or.inl h
      · exact Or.inr h
theorem cycle2_exact (rs : List Rel2) :
    ((path2 rs false false || path2 rs true true)=true) ↔
      ∃ x, pathWitness rs x x := by
  rw [Bool.or_eq_true,path2_exact,path2_exact]
  constructor
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨x,h⟩
    cases x
    · exact Or.inl h
    · exact Or.inr h
def perm2 (b : Bool) : Rel2 := fun x y => (Bool.xor x y)==b
theorem compose_perm2 (a b : Bool) :
    compose2 (perm2 a) (perm2 b)=perm2 (Bool.xor a b) := by
  funext x y
  cases a <;> cases b <;> cases x <;> cases y <;> rfl
theorem path_perm2 (bs : List Bool) :
    path2 (bs.map perm2)=perm2 (bs.foldr (fun a b => Bool.xor a b) false) := by
  induction bs with
  | nil => funext x y; cases x <;> cases y <;> rfl
  | cons b bs ih =>
    simp only [List.map_cons,path2,List.foldr_cons,ih,compose_perm2]
theorem parity_cycle_exact (bs : List Bool) :
    (∃ x, pathWitness (bs.map perm2) x x) ↔
      bs.foldr (fun a b => Bool.xor a b) false = false := by
  rw [←cycle2_exact,path_perm2]
  generalize bs.foldr (fun a b => Bool.xor a b) false = v
  cases v <;> decide
#print axioms cycle2_exact
#print axioms parity_cycle_exact
