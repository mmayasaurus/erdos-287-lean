import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
open scoped BigOperators
namespace ConditionalParity

/-- A locally certified conditional parity equation can be written
as a quadratic equation over F₂. -/
theorem conditional_to_quadratic (z a b : ZMod 2) (h : z=1→a+b=1) :
    z*(1+a+b)=0 := by
  have hz0 : ∀ t : ZMod 2,t=0∨t=1 := by decide +kernel
  have hz := hz0 z
  rcases hz with rfl|h1
  · simp
  · have he:=h h1
    rw [h1,one_mul,add_assoc,he]
    decide +kernel

theorem quadratic_exclusion (z a b : ZMod 2)
    (h1 : z*(1+a+b)=0) (h2 : z=1) (h3 : a=b) : False := by
  rw [h2,h3,one_mul,add_assoc] at h1
  have hh : ∀ u : ZMod 2,u+u=0 := by decide +kernel
  rw [hh,add_zero] at h1
  exact one_ne_zero h1

/-- A sum of any finite collection of locally valid polynomial
evaluations, multiplied by arbitrary other evaluations, remains
zero. This is a small certificate checker for algebraic refutations. -/
theorem polynomial_certificate {X J : Type*} [Fintype J]
    (f g : J→X→ZMod 2)
    (hs : ∀ x, (∑ j,f j x*g j x)=1) :
    ¬ ∃ x,∀ j,f j x=0 := by
  rintro ⟨x,h⟩
  have he:=hs x
  simp [h] at he

#print axioms conditional_to_quadratic
#print axioms quadratic_exclusion
#print axioms polynomial_certificate
end ConditionalParity
