import CompactCarryFailureDecoder
import Mathlib.Data.Nat.ModEq
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Work only at the precision needed by the remaining digits. -/
def boundedFailure (p C:ℕ) : List ℕ→Option ℕ
 | [] => none
 | u::U =>
    let a := (C+u) % p^(U.length+1)
    if p∣a then (boundedFailure p (a/p) U).map Nat.succ else some 0

/-- The two lists may use different representatives at each shrinking
precision. -/
def digitCongruent (p:ℕ) : List ℕ→List ℕ→Prop
 | [],[] => True
 | u::U,v::V => u ≡ v [MOD p^(U.length+1)] ∧ digitCongruent p U V
 | _,_ => False

theorem digit_congruent_length (p:ℕ) (U V:List ℕ) (h:digitCongruent p U V):
    U.length=V.length := by
  induction U generalizing V with
  | nil => cases V <;> simp_all [digitCongruent]
  | cons u U ih =>
    cases V with
    | nil => simp [digitCongruent] at h
    | cons v V => exact congrArg Nat.succ (ih V h.2)

theorem carry_mod_div (p e a b:ℕ) (hp:0<p)
    (ha:p∣a) (hb:p∣b) (h:a ≡ b [MOD p^(e+1)]):
    a/p ≡ b/p [MOD p^e] := by
  obtain ⟨x,hx⟩:=ha
  obtain ⟨y,hy⟩:=hb
  rw [hx,hy,pow_succ'] at h
  unfold Nat.ModEq at h ⊢
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at h
  simpa [hx,hy,hp.ne',Nat.mul_comm] using Nat.eq_of_mul_eq_mul_left hp h

theorem bounded_failure_eq (p C D:ℕ) (U V:List ℕ) (hp:0<p)
    (h:digitCongruent p U V) (hc:C ≡ D [MOD p^U.length]):
    boundedFailure p C U=firstCarryFailure p D V := by
  induction U generalizing C D V with
  | nil => cases V <;> simp_all [digitCongruent,boundedFailure,firstCarryFailure]
  | cons u U ih =>
    cases V with
    | nil => simp [digitCongruent] at h
    | cons v V =>
      have hd: u ≡ v [MOD p^(U.length+1)]:=h.1
      have ht:digitCongruent p U V:=h.2
      have he:(C+u)%p^(U.length+1) ≡ D+v [MOD p^(U.length+1)]:=
        (Nat.mod_modEq _ _).trans (hc.add hd)
      have heq:p ∣ (C+u)%p^(U.length+1) ↔ p∣D+v:=
        he.dvd_iff (dvd_pow_self p (by omega))
      simp only [boundedFailure,firstCarryFailure]
      by_cases hdiv:p∣(C+u)%p^(U.length+1)
      · have hdiv':p∣D+v:=heq.mp hdiv
        rw [if_pos hdiv,if_pos hdiv']
        rw [ih _ _ V ht (carry_mod_div p U.length _ _ hp hdiv hdiv' he)]
      · rw [if_neg hdiv,if_neg (fun hn=>hdiv (heq.mpr hn))]

theorem bounded_failure_same (p C:ℕ) (U:List ℕ) (hp:0<p):
    boundedFailure p C U=firstCarryFailure p C U := by
  apply bounded_failure_eq p C C U U hp _ (Nat.ModEq.refl _)
  induction U with
  | nil => trivial
  | cons u U ih => exact ⟨Nat.ModEq.refl _,ih⟩

theorem bounded_fixture :
    boundedFailure 2 0 [8,4,2,1]=none ∧ boundedFailure 2 0 [8,4,2,0]=some 3 := by decide +kernel
#print axioms bounded_failure_eq
#print axioms bounded_failure_same
#print axioms bounded_fixture
end Erdos287
