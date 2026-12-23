module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
@[expose] public section
namespace Erdos287
open Finset
/-- For subset sums of weights, the signed difference operator is
a finite difference. Any constant function is annihilated. -/
def signedEval {R : Type*} [CommRing R] (f : R→R) (a : R) : List R→R
  | []=>f a
  | w::ws=>signedEval f a ws - signedEval f (a+w) ws
theorem signedEval_add {R : Type*} [CommRing R] (f g : R→R) (a : R) (ws : List R) :
    signedEval (fun x=>f x+g x) a ws=signedEval f a ws+signedEval g a ws := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih => simp only [signedEval,ih]; abel
theorem signedEval_sub {R : Type*} [CommRing R] (f g : R→R) (a : R) (ws : List R) :
    signedEval (fun x=>f x-g x) a ws=signedEval f a ws-signedEval g a ws := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih => simp only [signedEval,ih]; abel
theorem signedEval_const {R : Type*} [CommRing R] (c a w : R) (ws : List R) :
    signedEval (fun _=>c) a (w::ws)=0 := by
  have he : ∀ x : R, signedEval (fun _=>c) x ws=signedEval (fun _=>c) a ws := by
    induction ws with
    | nil => intro x; rfl
    | cons v ws ih => intro x; simp only [signedEval,ih,sub_self]
  simp only [signedEval,he,sub_self]
#print axioms signedEval_const
end Erdos287

namespace Erdos287
/-- Translate the base point, or instead translate the test function. -/
theorem signedEval_translate {R : Type*} [CommRing R] (f : R→R) (a b : R) (ws : List R) :
    signedEval (fun x=>f (x+b)) a ws=signedEval f (a+b) ws := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    simp only [signedEval,ih]
    have he : a+w+b=a+b+w := by abel
    rw [he]
theorem signedEval_difference {R : Type*} [CommRing R] (f : R→R) (a w : R) (ws : List R) :
    signedEval f a (w::ws) = signedEval (fun x=>f x-f (x+w)) a ws := by
  rw [signedEval,signedEval_sub,signedEval_translate]
#print axioms signedEval_difference
end Erdos287
