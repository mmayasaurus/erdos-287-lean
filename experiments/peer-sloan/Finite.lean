import Arithmetic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.NormNum

namespace OMA.R_Erdos287_erdos_287_R1_H2_R3

/-- Adjacent forbidden sites. The last pair uses a projection to 38 primes
on each side. The numerical certificate is external to this implication. -/
def H2 : Prop :=
  ∀ B : ℕ, 38 ≤ B → 1000000 * B ≤ 1116544 * 2 ^ 13475 →
    ∃ x : ℕ, x + 1 ≤ B ∧ (∑ n ∈ Finset.Ioc x B, 1 / (n : ℝ)) < 1 ∧
      ∀ y : ℕ, (y = x ∨ y = x + 1) →
        ∃ p D : ℕ, Nat.Prime p ∧ p ∣ y ∧ p ∣ D ∧
          (∀ n ∈ Finset.Icc 2 B, n ∣ D) ∧
          (∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) ∧
          ∀ W : Finset ℕ, W ⊆ Finset.Icc 2 B → (∀ n ∈ W, p ∣ n) →
            y ∈ W → ¬ p ∣ (∑ n ∈ W, D / n)

end OMA.R_Erdos287_erdos_287_R1_H2_R3
namespace Windows
open Finset

def Excluded (B y : ℕ) : Prop :=
  ∃ p D : ℕ, Nat.Prime p ∧ p ∣ y ∧ p ∣ D ∧
    (∀ n ∈ Finset.Icc 2 B, n ∣ D) ∧
    (∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) ∧
    ∀ W : Finset ℕ, W ⊆ Finset.Icc 2 B → (∀ n ∈ W, p ∣ n) →
      y ∈ W → ¬ p ∣ (∑ n ∈ W, D / n)

theorem through (D K : ℕ) (hm : dividesThrough D K = true) :
    ∀ j, 1 ≤ j → j ≤ K → j ∣ D := by
  induction K with
  | zero => omega
  | succ k ih =>
    simp only [dividesThrough, Bool.and_eq_true, beq_iff_eq] at hm
    intro j hj hle
    by_cases h : j = k+1
    · rw [h]; exact Nat.dvd_of_mod_eq_zero hm.1
    · exact ih hm.2 j hj (by omega)

theorem avoid_prod (p : ℕ) (hp : Nat.Prime p) (F : Finset ℕ)
    (he : ∀ i ∈ F, ¬ p ∣ i) : ¬ p ∣ ∏ i ∈ F, i := by
  induction F using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx]
    intro h
    exact (hp.dvd_mul.mp h).elim (he x (by simp))
      (ih fun i hi => he i (mem_insert_of_mem hi))

theorem impossible {B y p D K : ℕ} (hp : Nat.Prime p) (py : p ∣ y)
    (hm : dividesThrough D K = true) (dp : 0 < D)
    (bound : B < p*(K+1)) (small : K*D < p) : Excluded B y := by
  classical
  let F := (Icc 2 B).filter (fun n => ¬ p ∣ n)
  let R := ∏ i ∈ F, i
  have unit : ¬ p ∣ R := avoid_prod p hp F (fun i hi => (mem_filter.mp hi).2)
  have row (n : ℕ) (hn : n ∈ Icc 2 B) (hd : p ∣ n) :
      1 ≤ n/p ∧ n/p ≤ K ∧ (n/p) ∣ D ∧ n * (D / (n/p)) = p * D := by
    have he := Nat.mul_div_cancel' hd
    have h0 := (mem_Icc.mp hn).1
    have h1 : 1 ≤ n/p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
    have h2 : n/p ≤ K := by
      by_contra hf
      have := Nat.mul_le_mul_left p (show K+1 ≤ n/p by omega)
      rw [he] at this
      exact (not_le.mpr bound) (this.trans (mem_Icc.mp hn).2)
    have hh := through D K hm _ h1 h2
    refine ⟨h1,h2,hh,?_⟩
    calc
      _ = (p * (n/p)) * (D / (n/p)) := by rw [Nat.mul_div_cancel' hd]
      _ = _ := by rw [mul_assoc, Nat.mul_div_cancel' hh]
  refine ⟨p,p*D*R,hp,py, dvd_mul_of_dvd_left (dvd_mul_right _ _) _,?_,?_,?_⟩
  · intro n hn
    by_cases hd : p ∣ n
    · exact dvd_mul_of_dvd_left ⟨_,(row n hn hd).2.2.2.symm⟩ _
    · exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => i) (mem_filter.mpr ⟨hn,hd⟩ : n ∈ F)) _
  · intro n hn hd
    have hn0 : 0 < n := by have := (mem_Icc.mp hn).1; omega
    have nr : n ∣ R := dvd_prod_of_mem (fun i => i) (mem_filter.mpr ⟨hn,hd⟩ : n ∈ F)
    rw [Nat.mul_div_assoc _ nr]
    exact dvd_mul_of_dvd_left (dvd_mul_right p D) _
  · intro W hw hall hy hf
    have eqn (n : ℕ) (hn : n ∈ W) : p * D * R / n = D / (n/p) * R := by
      have hn0 : 0 < n := by have := (mem_Icc.mp (hw hn)).1; omega
      rw [← (row n (hw hn) (hall n hn)).2.2.2, mul_assoc, Nat.mul_div_cancel_left _ hn0]
    rw [sum_congr (rfl : W = W) eqn, ← sum_mul] at hf
    have hsum := (hp.dvd_mul.mp hf).resolve_right unit
    have cnt : W.card ≤ K := by
      have sub : W.image (fun n => n/p) ⊆ Icc 1 K := by
        intro i hi
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
        have a := row n (hw hn) (hall n hn)
        exact mem_Icc.mpr ⟨a.1,a.2.1⟩
      have inj : Set.InjOn (fun n => n/p) (W : Set ℕ) := by
        intro a ha b hb eq
        have := congrArg (fun t => p*t) eq
        change p*(a/p) = p*(b/p) at this
        rwa [Nat.mul_div_cancel' (hall a ha), Nat.mul_div_cancel' (hall b hb)] at this
      have := card_le_card sub
      rw [card_image_of_injOn inj, Nat.card_Icc] at this
      omega
    have pos : 0 < ∑ n ∈ W, D / (n/p) := by
      apply sum_pos _ ⟨y,hy⟩
      intro n hn
      have h := row n (hw hn) (hall n hn)
      exact Nat.div_pos (Nat.le_of_dvd dp h.2.2.1) h.1
    have upper : (∑ n ∈ W, D / (n/p)) ≤ K * D := by
      calc
        _ ≤ ∑ _n ∈ W, D := sum_le_sum (fun _ _ => Nat.div_le_self _ _)
        _ = W.card * D := by simp
        _ ≤ _ := Nat.mul_le_mul_right D cnt
    exact not_le.mpr small ((Nat.le_of_dvd pos hsum).trans upper)
end Windows
