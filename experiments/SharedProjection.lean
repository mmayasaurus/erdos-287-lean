import Mathlib.Tactic
open scoped BigOperators
namespace SharedProjection

/-- A pair of local constraints can reject any joint assignment if
their exact projections onto shared coordinates are disjoint. -/
def menu {X C : Type*} [DecidableEq C] (S : Finset X) (proj : X→C) : Finset C :=
  S.image proj

theorem projected_exclusion {X Y C : Type*} [DecidableEq C] (S : Finset X) (T : Finset Y)
    (f : X→C) (g : Y→C) (h : Disjoint (menu S f) (menu T g))
    (x : X) (y : Y) (hx : x∈S) (hy : y∈T) : f x≠g y := by
  intro he
  have hfx : f x∈menu S f := Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have hgy : g y∈menu T g := Finset.mem_image.mpr ⟨y,hy,rfl⟩
  rw [←he] at hgy
  exact Finset.disjoint_left.mp h hfx hgy

/-- A surviving projected common interface is necessary and sufficient
for compatibility of two local rows, regardless of their private variables. -/
theorem projected_compatibility {X Y C : Type*} [DecidableEq C] (S : Finset X) (T : Finset Y)
    (f : X→C) (g : Y→C) :
    (∃ x∈S,∃ y∈T,f x=g y) ↔ ¬ Disjoint (menu S f) (menu T g) := by
  classical
  constructor
  · rintro ⟨x,hx,y,hy,he⟩ h
    exact projected_exclusion S T f g h x y hx hy he
  · intro h
    rw [Finset.not_disjoint_iff] at h
    obtain ⟨c,hc1,hc2⟩ := h
    obtain ⟨x,hx,he1⟩ := Finset.mem_image.mp hc1
    obtain ⟨y,hy,he2⟩ := Finset.mem_image.mp hc2
    exact ⟨x,hx,y,hy,he1.trans he2.symm⟩

/-- Unary tests cannot distinguish equal and unequal pairs. -/
theorem equality_inequality_unary :
    (∀ a : Bool,∃ b : Bool,a=b) ∧
    (∀ a : Bool,∃ b : Bool,a≠b) ∧
    (∀ b : Bool,∃ a : Bool,a=b) ∧
    (∀ b : Bool,∃ a : Bool,a≠b) ∧
    ¬ (∃ a b : Bool,a=b ∧ a≠b) := by decide +kernel
#print axioms projected_exclusion
#print axioms projected_compatibility
#print axioms equality_inequality_unary
end SharedProjection
