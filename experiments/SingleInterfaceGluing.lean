import Mathlib.Tactic
/-! Leaf pruning is exact when every shared assignment extends to the
new row. The actual high effective-power contact theorem identifies
cases in which this interface has at most one coordinate. -/
theorem single_interface_extend {V : Type*} [DecidableEq V]
    (A B : Finset V) (v : V) (old : V→Bool)
    (R : (V→Bool)→Prop) (hinter : ∀ i∈A, i∈B → i=v)
    (hlocal : ∀ x y : V→Bool, (∀ i∈B, x i=y i) → R x → R y)
    (hcover : ∀ bit : Bool, ∃ y : V→Bool, y v=bit ∧ R y) :
    ∃ z : V→Bool, (∀ i∈A, z i=old i) ∧ R z := by
  obtain ⟨y,hy,hR⟩ := hcover (old v)
  let z : V→Bool := fun i => if i∈B then y i else old i
  refine ⟨z, ?_, hlocal y z ?_ hR⟩
  · intro i hi
    by_cases hb : i∈B
    · have hv := hinter i hi hb
      subst i
      simp [z,hb,hy]
    · simp [z,hb]
  · intro i hi
    simp [z,hi]
theorem single_interface_prune_iff {V : Type*} [DecidableEq V]
    (A B : Finset V) (v : V) (L R : (V→Bool)→Prop)
    (hinter : ∀ i∈A, i∈B → i=v)
    (hL : ∀ x y : V→Bool, (∀ i∈A, x i=y i) → L x → L y)
    (hR : ∀ x y : V→Bool, (∀ i∈B, x i=y i) → R x → R y)
    (hcover : ∀ bit : Bool, ∃ y : V→Bool, y v=bit ∧ R y) :
    (∃ x, L x ∧ R x) ↔ ∃ x, L x := by
  constructor
  · rintro ⟨x,hx,_⟩
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩
    obtain ⟨z,hz,hr⟩ := single_interface_extend A B v x R hinter hR hcover
    exact ⟨z,hL x z (fun i hi => (hz i hi).symm) hx,hr⟩
#print axioms single_interface_prune_iff
