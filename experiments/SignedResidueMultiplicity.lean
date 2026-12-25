import PrimitivePackingSignedTransfer
import Mathlib.Data.ZMod.Basic
open scoped BigOperators
/-! In distinct positive cofactors below p, a signed inverse residue
can be realized by at most two cofactor classes (one per sign).
The theorem is algebraic and applies to verified modular inverses. -/
theorem signed_inverse_same_sign_injective {F : Type*} [Field F]
    (a b v : F) (ha : a*v=1) (hb : b*v=1) : a=b := by
  have hv : v≠0 := by intro h; simp [h] at ha
  exact mul_right_cancel₀ hv (ha.trans hb.symm)
theorem signed_inverse_two_preimages {F I : Type*} [Field F] [DecidableEq I]
    (S : Finset I) (c : I→F) (sign : I→Bool) (v : F)
    (hinj : Set.InjOn c (↑S : Set I))
    (h : ∀ i∈S, c i*(if sign i then v else -v)=1) : S.card≤2 := by
  have hs : Set.InjOn sign (↑S : Set I) := by
    intro i hi j hj hs
    apply hinj hi hj
    have h1 := h i hi
    have h2 := h j hj
    rw [hs] at h1
    exact signed_inverse_same_sign_injective _ _ _ h1 h2
  have hc := Finset.card_image_of_injOn hs
  have hb := Finset.card_le_univ (S.image sign)
  rw [hc] at hb
  simpa using hb
#print axioms signed_inverse_two_preimages
