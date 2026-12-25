import TwoComponent109
import IntervalFamilyBridge
open scoped BigOperators
namespace TwoComponent109
def unsorted (x y z t : Bool) : List ℕ := fixed++
    [if x then 26 else 27,if y then 107 else 108,if z then 49 else 50,if t then 75 else 76]
def ordered (x y z t : Bool) : List ℕ :=
    (List.range' 25 85).filter fun n=>decide (n∈unsorted x y z t)
def gapb : List ℕ → Bool
  | [] | [_] => true
  | a::b::xs => decide (a<b ∧ b≤a+2) && gapb (b::xs)
theorem gapb_sound : ∀ L : List ℕ, gapb L=true → Erdos287.smallGaps L
  | [], _ => trivial
  | [_], _ => trivial
  | a::b::xs, h => by
    simp only [gapb,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,gapb_sound (b::xs) h.2⟩
set_option maxHeartbeats 0 in
theorem ordered_gap (x y z t : Bool) : Erdos287.smallGaps (ordered x y z t) := by
  apply gapb_sound
  cases x <;> cases y <;> cases z <;> cases t <;> decide +kernel
set_option maxHeartbeats 0 in
theorem actual_mass (x y z t : Bool) : ((ordered x y z t).map fun n : ℕ=>(1:ℚ)/n).sum=termSum x y z t := by
  cases x <;> cases y <;> cases z <;> cases t <;> decide +kernel
theorem ordered_exclusion (x y z t : Bool) : ((ordered x y z t).map fun n : ℕ=>(1:ℚ)/n).sum≠1 := by
  rw [actual_mass]
  exact actual_exclusion x y z t
#print axioms ordered_gap
#print axioms ordered_exclusion
end TwoComponent109
