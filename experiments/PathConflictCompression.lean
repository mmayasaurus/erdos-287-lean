module
public import Std
@[expose] public section
namespace Erdos287

/-- Each row has a left and right contact. A transmission row
can support either contact separately but cannot support both.
If the left endpoint is asked to cover the first edge, every
successive row is forced to cover the next. -/
theorem path_forces_right (n : Nat) (L R : Nat → Bool)
    (hfirst : L 0 = true)
    (hrow : ∀ i, i < n → L i = true → R i = false)
    (hedge : ∀ i, i < n → R i = true ∨ L (i+1) = true) :
    L n = true := by
  induction n with
  | zero => exact hfirst
  | succ n ih =>
    have h := ih (fun i hi => hrow i (by omega)) (fun i hi => hedge i (by omega))
    have hr := hrow n (by omega) h
    have he := hedge n (by omega)
    simpa [hr] using he

/-- A chain of transmission rows is infeasible with both exterior
requests forced.  This uses no arithmetic hypotheses. -/
theorem path_conflict (n : Nat) (L R : Nat → Bool)
    (hfirst : L 0 = true) (hlast : R n = true)
    (hrow : ∀ i, i ≤ n → L i = true → R i = false)
    (hedge : ∀ i, i < n → R i = true ∨ L (i+1) = true) :
    False := by
  have h := path_forces_right n L R hfirst (fun i hi => hrow i (by omega)) hedge
  have h' := hrow n (by omega) h
  simp [hlast] at h'

/-- If one exterior edge can be covered outside the chain, there
is an abstract contact assignment meeting all remaining edges.
The rows admit each singleton contact, so no additional constraint
comes from these internal edges. -/
theorem path_contact_assignment (n : Nat) (A B : Bool)
    (h : A = true ∨ B = true) :
    ∃ L R : Nat → Bool,
      (A = true ∨ L 0 = true) ∧ (B = true ∨ R n = true) ∧
      (∀ i, i ≤ n → ¬(L i = true ∧ R i = true)) ∧
      (∀ i, i < n → R i = true ∨ L (i+1) = true) := by
  rcases h with ha | hb
  · refine ⟨fun _ => false, fun _ => true, ?_, ?_, ?_, ?_⟩ <;> simp [ha]
  · refine ⟨fun _ => true, fun _ => false, ?_, ?_, ?_, ?_⟩ <;> simp [hb]

/-- Exact abstract path reduction: the internal chain exists if and
only if one external contact is covering. -/
theorem path_contact_equiv (n : Nat) (A B : Bool) :
  (∃ L R : Nat → Bool,
      (A = true ∨ L 0 = true) ∧ (B = true ∨ R n = true) ∧
      (∀ i, i ≤ n → ¬(L i = true ∧ R i = true)) ∧
      (∀ i, i < n → R i = true ∨ L (i+1) = true)) ↔
      A = true ∨ B = true := by
  constructor
  · rintro ⟨L,R,hA,hB,hrow,hedge⟩
    by_cases ha : A = true
    · exact Or.inl ha
    by_cases hb : B = true
    · exact Or.inr hb
    exfalso
    have hl : L 0 = true := hA.resolve_left ha
    have hr : R n = true := hB.resolve_left hb
    exact path_conflict n L R hl hr (fun i hi hl' => by
      cases he : R i
      · rfl
      · exact False.elim (hrow i hi ⟨hl',he⟩)) hedge
  · exact path_contact_assignment n A B

#print axioms path_contact_equiv
end Erdos287
