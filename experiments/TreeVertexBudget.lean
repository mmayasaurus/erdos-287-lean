module
public import CompactMultiForced
@[expose] public section
namespace Erdos287
/-- All Boolean choices of n edge orientations. -/
def edgeMasks : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (edgeMasks n).map (false::·) ++ (edgeMasks n).map (true::·)
theorem mem_edgeMasks (xs : List Bool) : xs ∈ edgeMasks xs.length := by
  induction xs with
  | nil => simp [edgeMasks]
  | cons x xs ih =>
    cases x
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨xs,ih,rfl⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨xs,ih,rfl⟩
/-- Contributions of child subtrees; true means that the parent is
required, false means that the child is required. -/
def childBudget : List Bool → List (Nat×Nat) → Nat
  | b::bs, c::cs => (if b then c.1 else c.2) + childBudget bs cs
  | _, _ => 0
theorem childBudget_sound (bs : List Bool) (cs : List (Nat×Nat)) (vs : List Nat)
    (h : List.Forall₂ (fun bc v=>v≤if bc.1 then bc.2.1 else bc.2.2) (bs.zip cs) vs) :
    vs.sum≤childBudget bs cs := by
  induction bs generalizing cs vs with
  | nil =>
    cases vs with
    | nil => simp
    | cons v vs => cases h
  | cons b bs ih =>
    cases cs with
    | nil =>
      cases vs with
      | nil => simp
      | cons v vs => cases h
    | cons c cs =>
      cases vs with
      | nil => simp [childBudget]
      | cons v vs =>
        have hh := List.forall₂_cons.mp h
        exact Nat.add_le_add hh.1 (ih cs vs hh.2)
def vertexBudget (row : List Bool→Nat) (cs : List (Nat×Nat)) : Nat :=
  ((edgeMasks cs.length).map (fun bs=> row bs + childBudget bs cs)).foldr max 0
theorem fold_max_ge (xs : List Nat) (x : Nat) (h : x∈xs) : x≤xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with h|h
    · subst x; exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)
/-- One vertex's local modular mass bound combines with child certificates,
using only its incident orientations, not the entire tree. -/
theorem tree_vertex_budget (row : List Bool→Nat) (cs : List (Nat×Nat))
    (bs : List Bool) (r : Nat) (vs : List Nat)
    (hlen : bs.length=cs.length) (hr : r≤row bs)
    (h : List.Forall₂ (fun bc v=>v≤if bc.1 then bc.2.1 else bc.2.2) (bs.zip cs) vs) :
    r+vs.sum≤vertexBudget row cs := by
  apply (Nat.add_le_add hr (childBudget_sound bs cs vs h)).trans
  apply fold_max_ge
  apply List.mem_map.mpr
  refine ⟨bs,?_,rfl⟩
  rw [←hlen]
  exact mem_edgeMasks bs
#print axioms tree_vertex_budget
end Erdos287
