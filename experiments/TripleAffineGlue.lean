import NonlinearTriple59
open scoped BigOperators
namespace TripleAffineGlue
open NonlinearTriple59
/-- One global witness matching all three local affine points.
Outside their union the value is arbitrary (false). -/
noncomputable def global (i : Fin 59) : Bool :=
  if h : ∃ j : Fin 6, idx25 j=i then aff25 (Classical.choose h)
  else if h : ∃ j : Fin 8, idx121 j=i then aff121 (Classical.choose h)
  else if h : ∃ j : Fin 6, idx23 j=i then aff23 (Classical.choose h)
  else false

theorem inj25 : ∀ a b : Fin 6,idx25 a=idx25 b→a=b := by decide +kernel
theorem inj121 : ∀ a b : Fin 8,idx121 a=idx121 b→a=b := by decide +kernel
theorem inj23 : ∀ a b : Fin 6,idx23 a=idx23 b→a=b := by decide +kernel

theorem global25 (i : Fin 6) : global (idx25 i)=aff25 i := by
  unfold global
  have h : ∃ j : Fin 6,idx25 j=idx25 i := ⟨i,rfl⟩
  rw [dif_pos h]
  congr 1
  exact inj25 _ _ (Classical.choose_spec h)

theorem global121 (i : Fin 8) : global (idx121 i)=aff121 i := by
  unfold global
  split_ifs with h h'
  · exact glue25_121 _ _ (Classical.choose_spec h)
  · congr 1
    exact inj121 _ _ (Classical.choose_spec h')
  all_goals exact (h' ⟨i,rfl⟩).elim

theorem global23 (i : Fin 6) : global (idx23 i)=aff23 i := by
  unfold global
  split_ifs with h h' h''
  · exact glue25_23 _ _ (Classical.choose_spec h)
  · exact glue121_23 _ _ (Classical.choose_spec h')
  · congr 1
    exact inj23 _ _ (Classical.choose_spec h'')
  · exact (h'' ⟨i,rfl⟩).elim

theorem all_affine_consistent :
    ∃ x : Fin 59→Bool,
      (∀ c : Fin 6→ZMod 2,∀ t : ZMod 2,
        (∀ y : Fin 6→Bool,row25 y=23→aff c y=t)→aff c (fun i=>x (idx25 i))=t) ∧
      (∀ c : Fin 8→ZMod 2,∀ t : ZMod 2,
        (∀ y : Fin 8→Bool,row121 y=41→aff c y=t)→aff c (fun i=>x (idx121 i))=t) ∧
      (∀ c : Fin 6→ZMod 2,∀ t : ZMod 2,
        (∀ y : Fin 6→Bool,row23 y=21→aff c y=t)→aff c (fun i=>x (idx23 i))=t) := by
  refine ⟨global,?_,?_,?_⟩
  · intro c t h
    exact (congrArg (aff c) (funext global25)).trans (aff25_witness c t h)
  · intro c t h
    exact (congrArg (aff c) (funext global121)).trans (aff121_witness c t h)
  · intro c t h
    exact (congrArg (aff c) (funext global23)).trans (aff23_witness c t h)
#print axioms all_affine_consistent
end TripleAffineGlue
