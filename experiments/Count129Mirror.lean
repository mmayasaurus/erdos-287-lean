module
public import DyadicCountGeneralStep
public import Mathlib.Data.ZMod.Basic
@[expose] public section
namespace Erdos287
/-- A zero parent count forces both child counts to zero; a
reflection-induced equality extends that zero to an additional
site whose positivity is already known. -/
theorem mirror_forces_parent {G : Type*} [AddCommGroup G]
    (f g : G→ℤ) (h V x : G)
    (hrec : ∀ z,f z=g z+g (z-h))
    (hreflect : ∀ z,f z=f (V-z))
    (hc : V-x=x+h)
    (hn : ∀ z,0≤g z) (hpos : 0<g (x+h)) :
    0<f x := by
  have he:=deletion_mirror_transfer f g h V x hrec hreflect hc
  have hh:=hrec x
  have hx:=hn x
  omega
#print axioms mirror_forces_parent
end Erdos287
