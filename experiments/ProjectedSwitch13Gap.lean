import ProjectedSwitch13
import RowSupportHeight
open Erdos287
namespace ProjectedSwitch13
def actual (x y z : Bool) : List ℕ :=
  (List.range' 21 40).filter (fun n=>
    decide ((n=26 → x=true) ∧ (n=27 → x=false) ∧
      (n=38 → y=true) ∧ (n=39 → y=false) ∧
      (n=52 → z=true) ∧ (n=53 → z=false)))
def gapb : List ℕ → Bool
  | [] | [_] => true
  | a::b::xs => decide (a<b ∧ b≤a+2) && gapb (b::xs)
theorem gapb_sound : ∀ L : List ℕ, gapb L=true → smallGaps L
  | [], _ => trivial
  | [_], _ => trivial
  | a::b::xs, h => by
    simp only [gapb,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,gapb_sound (b::xs) h.2⟩
theorem all_gap_valid (x y z : Bool) : smallGaps (actual x y z) := by
  apply gapb_sound
  cases x <;> cases y <;> cases z <;> decide +kernel
theorem actual_mass (x y z : Bool) : unitSum (actual x y z)=termSum x y z := by
  cases x <;> cases y <;> cases z <;> decide +kernel
theorem actual_row (x y z : Bool) (h : unitSum (actual x y z)=1) :
    x≠y ∧ x=z := projected_switch x y z ((actual_mass x y z).symm.trans h)
#print axioms all_gap_valid
#print axioms actual_row
end ProjectedSwitch13
