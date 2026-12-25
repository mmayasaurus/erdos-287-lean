import ExactOneTriangle
open Erdos287
namespace Erdos287.ExactOneTriangle
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def retained (x y z : Bool) (n : Nat) : Bool :=
    decide (n%49≠0 ∧ n%121≠0 ∧ n%169≠0 ∧ n∉[917,1261,1397] ∧
      (n=858 → x=true) ∧ (n=1365 → y=true) ∧ (n=1463 → z=true))
def ordered (x y z : Bool) : List Nat := (List.range' 538 983).filter (retained x y z)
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
#print axioms ordered_gap
theorem actual_nodup (x y z : Bool) : (actual x y z).Nodup := by
  unfold actual
  rw [List.nodup_append]
  refine ⟨(List.nodup_range').filter _,?_,?_⟩
  · cases x <;> cases y <;> cases z <;> decide +kernel
  · intro a ha b hb h
    subst b
    have hf := (List.mem_filter.mp ha).2
    have ht := of_decide_eq_true hf
    cases x <;> cases y <;> cases z <;> simp [optional] at hb <;> rcases ht with ⟨_,_,_,hh⟩ <;> simp_all
theorem ordered_perm (x y z : Bool) : (ordered x y z).Perm (actual x y z) := by
  apply List.perm_of_nodup_nodup_toFinset_eq ((List.nodup_range').filter _) (actual_nodup x y z)
  ext n
  simp only [List.mem_toFinset,ordered,List.mem_filter,retained,decide_eq_true_eq,actual,List.mem_append,optional, fixed]
  cases x <;> cases y <;> cases z <;> simp [List.mem_range'_1] <;> omega
theorem ordered_exclusion (x y z : Bool) : unitSum (ordered x y z)≠1 := by
  unfold unitSum
  rw [((ordered_perm x y z).map _).sum_eq]
  exact no_unit_sum x y z
#print axioms ordered_exclusion
end Erdos287.ExactOneTriangle
