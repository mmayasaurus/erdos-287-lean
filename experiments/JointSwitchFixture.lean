import Mathlib.Tactic
open scoped BigOperators
namespace JointSwitchFixture

def base : ℕ := 80238745553
def D : ℕ := 80313433200
def weights : Fin 7→ℕ := ![1115464350,608435100,382444920,262462200,191222460,145495350,114406600]
def switchMass (mask : Fin 128) : ℕ :=
  base+∑ i : Fin 7, if mask.val.testBit i.val then weights i else 0

def menu (q : ℕ) : Finset (Fin 128) := Finset.univ.filter fun m=>switchMass m % q = D%q

theorem menus31 : menu 31 = {28,41,77,80,118} := by decide +kernel
theorem menus37 : menu 37 = {14,45,84,95,99} := by decide +kernel
theorem joint_incompatible : Disjoint (menu 31) (menu 37) := by
  rw [menus31,menus37]
  decide +kernel
theorem unary_survival : ∀ q : Fin 2, ∀ i : Fin 7,
    (∃ m∈menu (if q.val=0 then 31 else 37),m.val.testBit i.val=true) ∧
    (∃ m∈menu (if q.val=0 then 31 else 37),m.val.testBit i.val=false) := by decide +kernel
theorem mass_bracket : switchMass 0 < D ∧ D < switchMass 127 := by decide +kernel
theorem no_switch_mass (m : Fin 128) : switchMass m ≠ D := by
  intro h
  have h1 : m∈menu 31 := by simp [menu,h]
  have h2 : m∈menu 37 := by simp [menu,h]
  exact Finset.disjoint_left.mp joint_incompatible h1 h2

def denomList (mask : Fin 128) : List ℕ :=
  (List.range' 7 22).filter fun d =>
    if d%3=1 then true else if d%3=2 then mask.val.testBit ((d-8)/3)
    else !(mask.val.testBit ((d-9)/3))

theorem gap_valid : ∀ m : Fin 128, (denomList m).head?=some 7 ∧
    (denomList m).getLast?=some 28 ∧
    (denomList m).IsChain (fun a b=>a<b ∧ b≤a+2) := by decide +kernel

theorem mass_transfer : ∀ m : Fin 128,
    (D:ℚ)*((denomList m).map fun d=>(1:ℚ)/d).sum = (switchMass m:ℚ) := by decide +kernel

theorem branch_excluded (m : Fin 128) :
    ((denomList m).map fun d=>(1:ℚ)/d).sum ≠ 1 := by
  intro h
  have he:=mass_transfer m
  rw [h,mul_one] at he
  exact no_switch_mass m (by exact_mod_cast he.symm)

#print axioms joint_incompatible
#print axioms unary_survival
#print axioms branch_excluded
#print axioms gap_valid
end JointSwitchFixture
