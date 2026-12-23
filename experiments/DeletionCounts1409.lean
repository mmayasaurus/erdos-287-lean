module
public import Mathlib.Tactic.Ring
public import DyadicCountForce
public import Mathlib.Data.ZMod.Basic
@[expose] public section
namespace Erdos287
/-- Rosa's specific new order-three deletion-count certificate.
The parent count at the anchored target 121 must be positive
whenever child counts obey recurrence, reflection and the
positive short-sum test at 385. -/
theorem deletion_1409 (f : ZMod 1409→ℤ) (g : ℕ→ZMod 1409→ℤ)
    (hrec : ∀ i<4,∀ y, f y=g i y+g i (y-((2^i:ℕ):ZMod 1409)*1321))
    (hsym : ∀ y,f y=f (329-y))
    (hn : ∀ i<4,∀ y,0≤g i y)
    (hpos : 0<g 0 385) : 0<f 121 := by
  let h : ℕ→ZMod 1409 := fun i=>((2^i:ℕ):ZMod 1409)*1321
  have hstep : ∀ i<4,h (i+1)=h i+h i := by
    intro i hi
    simp [h,pow_succ,Nat.cast_mul]
    ring
  have hend : f (121-h 4)=f (121-h 0) := by
    have he := hsym ((121:ZMod 1409)-h 4)
    have hh : (329:ZMod 1409)-(121-h 4)=121-h 0 := by decide +kernel
    rwa [hh] at he
  have hpos' : 0<g 0 (121-h 0-h 0-h 0) := by
    have hh : (121:ZMod 1409)-h 0-h 0-h 0=385 := by decide +kernel
    rwa [hh]
  exact count_chain_forces_target 4 h f g 121 hstep hrec hend hn 0 (by decide) hpos'
#print axioms deletion_1409
end Erdos287
