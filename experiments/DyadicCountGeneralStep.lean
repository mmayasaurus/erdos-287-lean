module
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open Finset
/-- A deletion shift h can telescope between any even multiple u
and the preceding odd multiple u-h. The usual 2h→h edge is the
shortest instance; this version permits arbitrary admissible paths. -/
theorem deletion_difference_step {G : Type*} [AddCommGroup G]
    (f g : G→ℤ) (h x y : G)
    (hrec : ∀ z,f z=g z+g (z-h)) (h₁ : f (y+h)=f y) :
    g (y-h)=g (y+h) := by
  have ha:=hrec (y+h)
  have hb:=hrec y
  have he : y+h-h=y := by abel
  rw [he] at ha
  omega

/-- If a zero count is reflected around a midpoint, the adjacent
child counts along the two deleted shifts must agree. -/
theorem deletion_mirror_transfer {G : Type*} [AddCommGroup G]
    (f g : G→ℤ) (h V x : G)
    (hrec : ∀ z,f z=g z+g (z-h))
    (hreflect : ∀ z,f z=f (V-z))
    (hc : V-x=x+h) :
    g (x-h)=g (x+h) :=
  deletion_difference_step f g h x x hrec (by rw [←hc,←hreflect])
#print axioms deletion_mirror_transfer
end Erdos287
