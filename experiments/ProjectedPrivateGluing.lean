import ProjectedExactOne
/-! If every row has a genuinely private residual variable, local
existential elimination is exact globally, once shared values are fixed. -/
theorem private_glue {ι α β : Type*} (R : ι→α→β→Prop) (u : ι→α) :
    (∃ v : ι→β, ∀ i,R i (u i) (v i)) ↔ ∀ i,∃ b,R i (u i) b := by
  constructor
  · rintro ⟨v,hv⟩ i
    exact ⟨v i,hv i⟩
  · intro h
    exact ⟨fun i=>Classical.choose (h i),fun i=>Classical.choose_spec (h i)⟩
#print axioms private_glue
theorem projected_cycle_exact {ι α β : Type*} (R : ι→α→α→β→Prop)
    (f : ι→ι) (u : ι→α) :
    (∃ v : ι→β,∀ i,R i (u i) (u (f i)) (v i)) ↔
      ∀ i,∃ b,R i (u i) (u (f i)) b := by
  exact private_glue (fun i a b=>R i a (u (f i)) b) u
#print axioms projected_cycle_exact
