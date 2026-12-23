module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel
@[expose] public section
namespace Erdos287
open Finset
/-- Transport a signed count vector between two removal sites:
the finite geometric difference telescope. -/
theorem signed_transport_step {G C : Type*} [AddCommGroup G] [AddCommGroup C]
    (f : G→C) (w t : G) (k : Nat) :
    (∑ j∈range k,f (t-j•w))-
      (∑ j∈range k,f (t-w-j•w)) =
    f t-f (t-k•w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ]
    have he : t-w-k•w=t-(k+1)•w := by rw [add_nsmul,one_nsmul]; abel
    rw [he]
    calc
      _ = ((∑ j∈range k,f (t-j•w))-(∑ j∈range k,f (t-w-j•w))) + f (t-k•w)-f (t-(k+1)•w) := by abel
      _ = _ := by rw [ih]; abel
#print axioms signed_transport_step
end Erdos287
