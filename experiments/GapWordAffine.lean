import SurplusSwitchStarts
import Mathlib.Algebra.BigOperators.ModEq
open scoped BigOperators
namespace Erdos287

/-- Interior weights of the successive endpoints of a word of gaps.
The starting endpoint is not included; the final endpoint is included. -/
def gapWordWeight (w : ℕ → ℤ) (a : ℕ) : List ℕ → ℤ
  | [] => 0
  | d::ds => w (a+d)+gapWordWeight w (a+d) ds

theorem gapWordWeight_append (w : ℕ → ℤ) (a : ℕ) (xs ys : List ℕ) :
    gapWordWeight w a (xs++ys) =
      gapWordWeight w a xs + gapWordWeight w (a+xs.sum) ys := by
  induction xs generalizing a with
  | nil => simp [gapWordWeight]
  | cons x xs ih =>
    simp only [List.cons_append,gapWordWeight,List.sum_cons]
    rw [ih]
    rw [Nat.add_assoc]
    ring

/-- One adjacent swap changes precisely one reciprocal-weight site. -/
theorem gap_word_switch (w : ℕ → ℤ) (a : ℕ) (pre post : List ℕ) :
    gapWordWeight w a (pre++1::2::post) -
      gapWordWeight w a (pre++2::1::post) =
        w (a+pre.sum+1)-w (a+pre.sum+2) := by
  rw [gapWordWeight_append,gapWordWeight_append]
  simp only [gapWordWeight]
  have he : a+pre.sum+1+2=a+pre.sum+2+1 := by omega
  rw [he]
  ring

/-- When at least two unit gaps are available, every interior adjacent
difference is realized by two words with the prescribed gap counts. -/
theorem surplus_switch_realized (U H a d : ℕ)
    (hU : 2≤U) (hH : 1≤H) (hd : d≤U+2*H-3) (w : ℕ → ℤ) :
    ∃ xs ys : List ℕ,
      xs.count 1=U ∧ xs.count 2=H ∧ ys.count 1=U ∧ ys.count 2=H ∧
      (∀ n ∈ xs, n=1 ∨ n=2) ∧ (∀ n ∈ ys, n=1 ∨ n=2) ∧
      gapWordWeight w a xs-gapWordWeight w a ys=w (a+d+1)-w (a+d+2) := by
  obtain ⟨h,hh,t,ht,he⟩ := surplus_switch_starts U H d hU hH hd
  let pre := List.replicate h 2 ++ List.replicate t 1
  let post := List.replicate (H-h-1) 2 ++ List.replicate (U-t-1) 1
  have h12 : ∀ n : ℕ, (List.replicate n (2:ℕ)).count 1=0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, ih]
  have h21 : ∀ n : ℕ, (List.replicate n (1:ℕ)).count 2=0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, ih]
  refine ⟨pre++1::2::post,pre++2::1::post,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp [pre,post,List.count_append,h12,h21]; omega)
  all_goals try (intro z hz; simp [pre,post] at hz; aesop)
  rw [gap_word_switch]
  have hp : pre.sum=d := by simp [pre,List.sum_replicate]; omega
  rw [hp]

#print axioms gap_word_switch
#print axioms surplus_switch_realized
end Erdos287
