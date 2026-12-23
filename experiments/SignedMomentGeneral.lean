module
public import SignedMomentDifference
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
@[expose] public section
namespace Erdos287
open Polynomial
open Polynomial
/-- Difference with a translate lowers the degree of every nonzero
polynomial, in any integral domain, even in positive characteristic. -/
theorem translate_difference_degree {R : Type*} [CommRing R] [IsDomain R]
    (P : R[X]) (w : R) (hp : P≠0) :
    (P-P.comp (X+C w)).degree<P.degree := by
  have hl : (P.comp (X+C w)).leadingCoeff=P.leadingCoeff := by
    rw [leadingCoeff_comp (by simp : (X+C w).natDegree≠0)]
    simp
  have hc : (P.comp (X+C w)).natDegree=P.natDegree := by
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
  have he : (P.comp (X+C w))≠0 := by
    intro e
    rw [e,leadingCoeff_zero] at hl
    exact hp (leadingCoeff_eq_zero.mp hl.symm)
  have hd : P.degree=(P.comp (X+C w)).degree := by
    rw [degree_eq_natDegree hp,degree_eq_natDegree he,hc]
  exact degree_sub_lt_left hd hp hl.symm
theorem low_degree_signed_zero {R : Type*} [CommRing R] [IsDomain R]
    (ws : List R) (P : R[X]) (a : R)
    (h : P.degree<(ws.length:WithBot Nat)) :
    signedEval (fun x=>P.eval x) a ws=0 := by
  induction ws generalizing P a with
  | nil =>
    have hp : P=0 := by
      by_contra hn
      rw [degree_eq_natDegree hn] at h
      simp at h
    simp [hp,signedEval]
  | cons w ws ih =>
    by_cases hp : P=0
    · subst P
      simp [signedEval_const]
    rw [signedEval_difference]
    let Q := P-P.comp (X+C w)
    have hd := translate_difference_degree P w hp
    have hq : Q.degree<(ws.length:WithBot Nat) := by
      have hp' : P.natDegree<ws.length+1 := by
        have hh := (natDegree_lt_iff_degree_lt hp).mpr h
        exact hh
      by_cases hz : Q=0
      · simp [hz]
      · change Q.degree<P.degree at hd
        rw [degree_eq_natDegree hz,degree_eq_natDegree hp] at hd
        rw [degree_eq_natDegree hz]
        norm_cast at hd ⊢
        omega
    have he : (fun x=>P.eval x-P.eval (x+w))=(fun x=>Q.eval x) := by
      funext x
      simp [Q,eval_comp]
    rw [he]
    exact ih Q a hq
#print axioms translate_difference_degree
#print axioms low_degree_signed_zero
end Erdos287

namespace Erdos287
open Polynomial
/-- Signed moments of order smaller than the number of free sites
vanish for any weights, including reduction modulo a prime. -/
theorem signed_power_moment_zero {R : Type*} [CommRing R] [IsDomain R]
    (ws : List R) (a : R) (j : Nat) (hj : j<ws.length) :
    signedEval (fun x=>x^j) a ws=0 := by
  have h : ((X:R[X])^j).degree<(ws.length:WithBot Nat) := by
    rw [degree_X_pow]
    exact_mod_cast hj
  have e := low_degree_signed_zero ws ((X:R[X])^j) a h
  simpa using e
#print axioms signed_power_moment_zero
end Erdos287
