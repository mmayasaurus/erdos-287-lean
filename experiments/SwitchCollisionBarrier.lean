import Mathlib.Tactic
open scoped BigOperators
namespace SwitchCollisionBarrier

def starts : Fin 4 → ℕ := ![74,77,259,924]
def flipMass (b : Fin 4→Bool) : ℚ :=
  ∑ i, if b i then (1:ℚ)/(starts i*(starts i+1):ℕ) else 0

def a : Fin 4→Bool := ![true,false,false,true]
def b : Fin 4→Bool := ![false,true,true,false]

theorem distinct_equal_count_mass :
    a ≠ b ∧ (Finset.univ.filter fun i => a i).card=2 ∧
    (Finset.univ.filter fun i => b i).card=2 ∧
    flipMass a=flipMass b := by
  refine ⟨?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  intro h
  have he := congrFun h 0
  have hn : a 0 ≠ b 0 := by decide +kernel
  exact hn he

theorem mass_not_injective : ¬ Function.Injective flipMass := by
  intro h
  exact distinct_equal_count_mass.1 (h distinct_equal_count_mass.2.2.2)

def denomList (z : Fin 4→Bool) : List ℕ :=
    (List.range' 73 854).filter fun d =>
      if d=74 then z 0 else if d=75 then !(z 0) else
      if d=77 then z 1 else if d=78 then !(z 1) else
      if d=259 then z 2 else if d=260 then !(z 2) else
      if d=924 then z 3 else if d=925 then !(z 3) else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem both_gap_valid :
    (denomList a).IsChain (fun a b=>a<b ∧ b≤a+2) ∧
    (denomList b).IsChain (fun a b=>a<b ∧ b≤a+2) ∧
    (denomList a).length=(denomList b).length ∧
    (denomList a).head?=some 73 ∧ (denomList b).head?=some 73 ∧
    (denomList a).getLast?=some 926 ∧ (denomList b).getLast?=some 926 := by decide +kernel

theorem exact_local_collision :
    (1:ℚ)/74+1/78+1/260+1/924 = 1/75+1/77+1/259+1/925 := by norm_num

/-- Equal local contributions may be embedded in any common outside
sum without changing equality. -/
theorem common_outside_collision (r : ℚ) :
    r+((1:ℚ)/74+1/78+1/260+1/924)=r+(1/75+1/77+1/259+1/925) := by
  rw [exact_local_collision]

#print axioms distinct_equal_count_mass
#print axioms both_gap_valid
#print axioms exact_local_collision
end SwitchCollisionBarrier
