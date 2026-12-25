import PrimitiveSix11
open scoped BigOperators
/-- The exact two-mask hypothesis implies the zero-subsum premise
needed for the two-triple modulo-11 obstruction. -/
theorem six_site_compression_impossible (w : Fin 6→ZMod 11) (x : Fin 6→Bool) (t : ZMod 11)
    (h0 : maskMass w x=t)
    (h : ∀ y,maskMass w y=t → y=x ∨ y=fun i=> !x i)
    (hd1 : signedWeight w x 0≠signedWeight w x 1 ∧
      signedWeight w x 0≠signedWeight w x 2 ∧ signedWeight w x 1≠signedWeight w x 2)
    (hd2 : signedWeight w x 3≠signedWeight w x 4 ∧
      signedWeight w x 3≠signedWeight w x 5 ∧ signedWeight w x 4≠signedWeight w x 5) : False := by
  exact primitive_six_two_triples_impossible (signedWeight w x)
    (fun S hn hp=>primitive_signed_row w x t h0 h S hn hp) hd1 hd2
#print axioms six_site_compression_impossible
/-- An exact two-mask row cannot contain a subset of signed changes
that forms a nonempty proper zero-sum block. -/
theorem complementary_row_forbids_zero_block {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]
    (w : I→G) (x : I→Bool) (t : G) (h0 : maskMass w x=t)
    (S : Finset I) (hS : S.Nonempty) (hproper : S≠Finset.univ)
    (hz : (∑ i∈S,signedWeight w x i)=0) :
    ∃ y,maskMass w y=t ∧ y≠x ∧ y≠(fun i=> !x i) := by
  refine ⟨flipMask x S,?_,?_,?_⟩
  · have he := signed_flip_change w x S
    rw [hz,sub_eq_zero] at he
    exact he.symm.trans h0
  · intro he
    obtain ⟨i,hi⟩ := hS
    have hi' := congrFun he i
    simp only [flipMask,hi,ite_true] at hi'
    cases hx:x i <;> simp [hx] at hi'
  · intro he
    have hu : ∀ i : I,i∈S := by
      intro i
      by_contra hn
      have hi := congrFun he i
      simp only [flipMask,hn,ite_false] at hi
      cases hx:x i <;> simp [hx] at hi
    exact hproper (Finset.eq_univ_of_forall hu)
#print axioms complementary_row_forbids_zero_block
