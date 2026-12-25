import GenericSwitchMass
import Cascade114Envelope
import Cascade114Base
import Cascade114Changes
import Cascade114R211
import Cascade114R53
import Cascade114R23
import Cascade114Pairs
open scoped BigOperators
namespace BlockCascade114
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] D base w start fixed
theorem no_target (x : Fin 114→Bool) : N x≠D := by
  intro h
  have h0 := (target211 x h).1
  have h1 := target53 x h h0
  have h2 := target529 x h
  exact Bool.noConfusion (h1.symm.trans h2)
#print axioms no_target
def termSum (x : Fin 114→Bool) : ℚ :=
  (fixed.map fun d=>(1:ℚ)/d).sum +
  ∑ i : Fin 114,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)
theorem mass_transfer (x : Fin 114→Bool) : (D:ℚ)*termSum x=(N x:ℚ) := by
  unfold termSum N
  rw [Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]
  exact generic_switch_transfer
    (fixed.map fun d=>(1:ℚ)/d).sum
    (fun i : Fin 114=>(1:ℚ)/(start i:ℕ))
    (fun i : Fin 114=>(1:ℚ)/(start i+1:ℕ))
    (D:ℚ) (base:ℚ) (fun i=>(w i:ℤ)) x base_exact (by intro i; exact_mod_cast change_exact i)
theorem exact_exclusion (x : Fin 114→Bool) : termSum x≠1 := by
  intro h
  have he:=mass_transfer x
  rw [h,mul_one] at he
  exact no_target x (by exact_mod_cast he.symm)



#print axioms exact_exclusion

end BlockCascade114
