import GenericSwitchMass
open scoped BigOperators
namespace ProjectedSwitch13
def D : ℕ := 9690712164777231700912800
def B : ℕ := 9672519390042441926385183
def w : Fin 3→ℤ := ![13804433283158449716400,6538942081496107760400,3516223572125265493800]
def start : Fin 3→ℕ := ![26,38,52]
def fixed : List ℕ := [21,22,23,24,25,28,29,30,31,32,33,34,35,36,37,40,41,42,43,44,45,46,47,48,49,50,51,54,55,56,57,58,59,60]
def N (x y z : Bool) : ℕ := B+(if x then 13804433283158449716400 else 0)+(if y then 6538942081496107760400 else 0)+(if z then 3516223572125265493800 else 0)
def termSum (x y z : Bool) : ℚ :=
    (fixed.map fun n=>(1:ℚ)/n).sum +
    (if x then (1:ℚ)/26 else 1/27) +
    (if y then (1:ℚ)/38 else 1/39) +
    (if z then (1:ℚ)/52 else 1/53)
theorem exact_mass (x y z : Bool) : (D:ℚ)*termSum x y z=(N x y z:ℚ) := by
  cases x <;> cases y <;> cases z <;> decide +kernel
theorem projected_switch (x y z : Bool) (h : termSum x y z=1) : x≠y ∧ x=z := by
  have hh:=exact_mass x y z
  rw [h,mul_one] at hh
  have he : N x y z=D := by exact_mod_cast hh.symm
  have hm := congrArg (fun n:ℕ=>n%13) he
  cases x <;> cases y <;> cases z <;> norm_num [N,B,D] at hm <;> simp_all
theorem exact_menu (x y z : Bool) :
    N x y z%13=D%13 ↔ x≠y ∧ x=z := by
  cases x <;> cases y <;> cases z <;> decide +kernel
theorem envelope : termSum false false false<1 ∧ 1<termSum true true true := by decide +kernel
theorem high : 60 < (13:ℕ)^2 := by decide
#print axioms projected_switch
#print axioms exact_menu
#print axioms envelope
end ProjectedSwitch13
