module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace Erdos287
/-- First two moments of the subset-sum multiset, with an arbitrary
basepoint. We use scaled identities to avoid division in positive
characteristic. -/
def ordinaryEval {R : Type*} [CommRing R] (f : R→R) (a : R) : List R→R
  | [] => f a
  | w::ws => ordinaryEval f a ws+ordinaryEval f (a+w) ws
def weightSquares {R : Type*} [CommRing R] (ws : List R) : R :=
  (ws.map (·^2)).sum
theorem ordinary_first_scaled {R : Type*} [CommRing R] (a : R) (ws : List R) :
    2*ordinaryEval (fun x=>x) a ws = 2^ws.length*(2*a+ws.sum) := by
  induction ws generalizing a with
  | nil => simp [ordinaryEval]
  | cons w ws ih =>
    simp only [ordinaryEval,List.length_cons,List.sum_cons]
    rw [pow_succ (2:R) ws.length]
    rw [mul_add,ih a,ih (a+w)]
    ring
theorem ordinary_second_scaled {R : Type*} [CommRing R] (a : R) (ws : List R) :
    4*ordinaryEval (fun x=>x^2) a ws =
      2^ws.length*((2*a+ws.sum)^2+weightSquares ws) := by
  induction ws generalizing a with
  | nil => simp [ordinaryEval,weightSquares]; ring
  | cons w ws ih =>
    simp only [ordinaryEval,List.length_cons,List.sum_cons]
    rw [pow_succ (2:R) ws.length]
    rw [mul_add,ih a,ih (a+w)]
    simp only [weightSquares,List.map_cons,List.sum_cons]
    ring
#print axioms ordinary_first_scaled
#print axioms ordinary_second_scaled
end Erdos287

namespace Erdos287
/-- The second moment of a translated signed-kernel mixture follows
from its zeroth, first, and second moments. This yields the ordinary
quadratic test for a convolution kernel. -/
theorem shifted_second_difference {R : Type*} [CommRing R]
    (a s : R) (ws : List R) :
    4*(ordinaryEval (fun x=>x^2) (a+s) ws-ordinaryEval (fun x=>x^2) a ws)=
      4*2^ws.length*s*(2*a+ws.sum+s) := by
  rw [mul_sub,ordinary_second_scaled,ordinary_second_scaled]
  ring
#print axioms shifted_second_difference
end Erdos287

namespace Erdos287
/-- For a symmetric pair of translations, linear terms cancel. -/
theorem symmetric_second_difference {R : Type*} [CommRing R]
    (a s : R) (ws : List R) :
    4*(ordinaryEval (fun x=>x^2) (a+s) ws+
       ordinaryEval (fun x=>x^2) (a-s) ws-
       2*ordinaryEval (fun x=>x^2) a ws) =
      8*2^ws.length*s^2 := by
  have h1 := shifted_second_difference a s ws
  have h2 := shifted_second_difference a (-s) ws
  rw [←sub_eq_add_neg] at h2
  linear_combination h1+h2
#print axioms symmetric_second_difference
end Erdos287

namespace Erdos287
/-- Two added symmetric pairs minus two removed symmetric pairs,
the precise ordinary kernel family in Rosa's example. -/
theorem norm_nine_moment_change {R : Type*} [CommRing R]
    (z a b c d : R) (ws : List R) :
    4*((ordinaryEval (fun x=>x^2) (z+a) ws+ordinaryEval (fun x=>x^2) (z-a) ws)+
       (ordinaryEval (fun x=>x^2) (z+b) ws+ordinaryEval (fun x=>x^2) (z-b) ws)-
       (ordinaryEval (fun x=>x^2) (z+c) ws+ordinaryEval (fun x=>x^2) (z-c) ws)-
       (ordinaryEval (fun x=>x^2) (z+d) ws+ordinaryEval (fun x=>x^2) (z-d) ws)) =
      8*2^ws.length*(a^2+b^2-c^2-d^2) := by
  linear_combination symmetric_second_difference z a ws+
    symmetric_second_difference z b ws-symmetric_second_difference z c ws-
    symmetric_second_difference z d ws
#print axioms norm_nine_moment_change
end Erdos287
