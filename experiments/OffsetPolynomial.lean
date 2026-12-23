module
public import SplitDenominators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Erdos287
open Polynomial

noncomputable def offsetPoly (xs : List Nat) : Polynomial Int :=
  (xs.map (fun d => X + C (d:Int))).prod

theorem offsetPoly_cons (a : Nat) (xs : List Nat) :
    offsetPoly (a::xs) = (X+C (a:Int))*offsetPoly xs := rfl

theorem eval_offsetPoly (xs : List Nat) (t : Nat) :
    (offsetPoly xs).eval (t:Int) = (denom (xs.map (·+t)):Int) := by
  induction xs with
  | nil => simp [offsetPoly,denom]
  | cons a xs ih =>
    rw [offsetPoly_cons,eval_mul,eval_add,eval_X,eval_C,ih]
    simp only [List.map_cons,denom,Nat.cast_mul,Nat.cast_add]
    ring

theorem eval_offsetDerivative (xs : List Nat) (t : Nat) :
    (derivative (offsetPoly xs)).eval (t:Int) = (numer (xs.map (·+t)):Int) := by
  induction xs with
  | nil => simp [offsetPoly,numer]
  | cons a xs ih =>
    rw [offsetPoly_cons,derivative_mul,derivative_add,derivative_X,derivative_C,add_zero,
      eval_add,eval_mul,eval_mul,eval_one,one_mul,eval_add,eval_X,eval_C,ih,eval_offsetPoly]
    simp only [List.map_cons,numer,Nat.cast_mul,Nat.cast_add]
    ring

theorem unitSum_polynomial_equiv (xs : List Nat) (t : Nat)
    (hp : ∀ d ∈ xs, 0<d+t) :
    unitSum (xs.map (·+t))=1 ↔ (offsetPoly xs-derivative (offsetPoly xs)).eval (t:Int)=0 := by
  have hpos : ∀ d ∈ xs.map (·+t),0<d := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    exact hp x hx
  rw [unitSum_one_iff _ hpos,eval_sub,eval_offsetPoly,eval_offsetDerivative]
  omega

theorem unitSum_polynomial_factor (xs : List Nat) (t : Nat)
    (hp : ∀ d ∈ xs, 0<d+t) (hs : unitSum (xs.map (·+t))=1) :
    X-C (t:Int) ∣ offsetPoly xs-derivative (offsetPoly xs) := by
  apply dvd_iff_isRoot.2
  exact (unitSum_polynomial_equiv xs t hp).1 hs

/-- The cleared logarithmic derivative identity gives a divisibility at
    every pole, even where evaluating the reciprocal sum is undefined. -/
theorem pole_eval_divisibility (xs : List Nat) (t z : Nat)
    (hp : ∀ d ∈ xs, 0<d+t) (hs : unitSum (xs.map (·+t))=1)
    (hz : (offsetPoly xs).eval (-(z:Int))=0) :
    (t+z:Int) ∣ (derivative (offsetPoly xs)).eval (-(z:Int)) := by
  have h := eval_dvd (x:=-(z:Int)) (unitSum_polynomial_factor xs t hp hs)
  rw [eval_sub,eval_X,eval_C,eval_sub,hz,zero_sub] at h
  have hh : -(t+z:Int) ∣ (derivative (offsetPoly xs)).eval (-(z:Int)) := by
    rw [show -(t+z:Int) = -(z:Int)-(t:Int) by ring]
    exact Int.dvd_neg.mp h
  exact Int.neg_dvd.mp hh

theorem offsetPoly_append (xs ys : List Nat) :
    offsetPoly (xs++ys)=offsetPoly xs*offsetPoly ys := by simp [offsetPoly,List.prod_append]

theorem pole_eval_derivative (pre post : List Nat) (z : Nat) :
    (derivative (offsetPoly (pre++z::post))).eval (-(z:Int)) =
      ((offsetPoly pre).eval (-(z:Int)))*((offsetPoly post).eval (-(z:Int))) := by
  rw [offsetPoly_append,offsetPoly_cons,derivative_mul,derivative_mul,
    derivative_add,derivative_X,derivative_C,add_zero]
  simp [eval_mul,eval_add]

theorem pole_necessary_product (pre post : List Nat) (t z : Nat)
    (hp : ∀ d ∈ pre++z::post, 0<d+t)
    (hs : unitSum ((pre++z::post).map (·+t))=1) :
    (t+z:Int) ∣ ((offsetPoly pre).eval (-(z:Int)))*((offsetPoly post).eval (-(z:Int))) := by
  have hz : (offsetPoly (pre++z::post)).eval (-(z:Int))=0 := by
    rw [offsetPoly_append,offsetPoly_cons]
    simp
  have h := pole_eval_divisibility (pre++z::post) t z hp hs hz
  rw [pole_eval_derivative] at h
  exact h

#print axioms pole_necessary_product
#print axioms pole_eval_divisibility
#print axioms unitSum_polynomial_factor
#print axioms unitSum_polynomial_equiv
end Erdos287
