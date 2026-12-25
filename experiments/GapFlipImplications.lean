import Mathlib.Tactic
section
variable {R : Type*}
/-- A site is fixed selected, fixed omitted, added by a block, or removed by it. -/
inductive ToggleSite (R : Type*) where
  | fixed (b : Bool)
  | add (r : R)
  | remove (r : R)
def ToggleSite.selected (s : ToggleSite R) (x : R→Bool) : Bool :=
  match s with
  | .fixed b => b
  | .add r => x r
  | .remove r => !x r
def ToggleSite.edge (s t : ToggleSite R) (x : R→Bool) : Prop :=
  match s,t with
  | .remove r,.add q => x r=true → x q=true
  | .add q,.remove r => x r=true → x q=true
  | _,_ => True
/-- For a pair of adjacent sites occupied at both global endpoints, the
gap clause is exactly the appropriate block implication. -/
theorem toggle_pair_iff (s t : ToggleSite R) (x : R→Bool)
    (h0 : s.selected (fun _=>false) || t.selected (fun _=>false))
    (h1 : s.selected (fun _=>true) || t.selected (fun _=>true)) :
    (s.selected x || t.selected x)=true ↔ s.edge t x := by
  cases s <;> cases t <;>
    simp_all [ToggleSite.selected,ToggleSite.edge,Bool.or_eq_true]
  all_goals grind
#print axioms toggle_pair_iff
end
section
variable {R E : Type*}
theorem all_gap_iff_edges (s t : E→ToggleSite R) (x : R→Bool)
    (h0 : ∀ e, (s e).selected (fun _=>false) || (t e).selected (fun _=>false))
    (h1 : ∀ e, (s e).selected (fun _=>true) || (t e).selected (fun _=>true)) :
    (∀ e, ((s e).selected x || (t e).selected x)=true) ↔
      (∀ e, (s e).edge (t e) x) := by
  constructor
  · intro h e
    exact (toggle_pair_iff (s e) (t e) x (h0 e) (h1 e)).mp (h e)
  · intro h e
    exact (toggle_pair_iff (s e) (t e) x (h0 e) (h1 e)).mpr (h e)
#print axioms all_gap_iff_edges
end
