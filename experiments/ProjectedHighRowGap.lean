import ProjectedHighRow
open Erdos287
namespace Erdos287.ProjectedHighRow
def ordered (x y z : Bool) : List ℕ :=
    (List.range' 16 28).filter (fun n=>decide ((n=28 → x=true) ∧ (n=35 → y=true) ∧ (n=42 → z=true)))
def gapb : List ℕ → Bool
  | [] | [_] => true
  | a::b::xs => decide (a<b ∧ b≤a+2) && gapb (b::xs)
theorem gapb_sound : ∀ L : List ℕ, gapb L=true → smallGaps L
  | [], _ => trivial
  | [_], _ => trivial
  | a::b::xs, h => by
    simp only [gapb,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,gapb_sound (b::xs) h.2⟩
theorem ordered_gap (x y z : Bool) : smallGaps (ordered x y z) := by
  apply gapb_sound
  cases x <;> cases y <;> cases z <;> decide +kernel
theorem ordered_perm (x y z : Bool) : (ordered x y z).Perm (actual x y z) := by
  cases x <;> cases y <;> cases z <;> decide +kernel
theorem ordered_row (x y z : Bool) (he : unitSum (ordered x y z)=1) :
    x≠y ∧ y=z := by
  have hmass : unitSum (ordered x y z)=unitSum (actual x y z) := by
    unfold unitSum
    exact ((ordered_perm x y z).map _).sum_eq
  have hpos : ∀ d∈actual x y z,0<d := by
    intro d hd
    have hh : ((actual x y z).all fun n=>decide (0<n))=true := by
      cases x <;> cases y <;> cases z <;> decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hh d hd)
  exact projected_row x y z ((unitSum_one_iff _ hpos).mp (hmass.symm.trans he))
#print axioms ordered_gap
#print axioms ordered_row
end Erdos287.ProjectedHighRow
