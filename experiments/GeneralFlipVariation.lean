import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Div

open Finset Polynomial
open scoped BigOperators Polynomial

namespace GeneralFlipVariation

theorem weighted_poly_zero {ι : Type*} (S : Finset ι)
    (x w : ι → ℚ) (k : ℕ) (H : ℚ[X])
    (hd : H.natDegree < k)
    (hm : ∀ j < k, ∑ i ∈ S, w i * x i ^ j = 0) :
    ∑ i ∈ S, w i * H.eval (x i) = 0 := by
  simp_rw [Polynomial.eval_eq_sum_range' hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have he : (∑ i ∈ S, w i * (H.coeff j * x i ^ j)) =
      H.coeff j * ∑ i ∈ S, w i * x i ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he, hm j (Finset.mem_range.mp hj), mul_zero]

theorem sign_certificate (P : ℚ[X]) (k : ℕ) (hk : 0 < k)
    (hd : P.natDegree ≤ k) (hA : 0 < P.eval 0)
    (hAB : P.eval 0 ≤ P.eval (-1)) :
    ∃ H : ℚ[X], H.natDegree < k ∧
      ∀ x : ℚ, 0 < x →
        H.eval x + P.eval 0 * P.eval (-1) / (x*(x+1)) =
         (((P.eval (-1) - P.eval 0)*x + P.eval (-1)) * P.eval x) / (x*(x+1)) := by
  let A := P.eval 0
  let B := P.eval (-1)
  let Q : ℚ[X] := (C (B-A)*X+C B)*P
  have h0 : Q.eval 0 = A*B := by simp [Q, A]; ring
  have h1 : Q.eval (-1) = A*B := by simp [Q, B]
  have hdiv : X - C (0:ℚ) ∣ Q - C (A*B) := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot, h0]
  obtain ⟨G,hG⟩ := hdiv
  have hG1 : G.eval (-1) = 0 := by
    have hh := congrArg (Polynomial.eval (-1)) hG
    simp [h1] at hh
    linarith [hh]
  have hdG : X - C (-1:ℚ) ∣ G := dvd_iff_isRoot.mpr hG1
  obtain ⟨H,hH⟩ := hdG
  refine ⟨H, ?_, ?_⟩
  · by_cases hz : H = 0
    · simp [hz, hk]
    have hn : (X - C (-1:ℚ)) ≠ 0 := X_sub_C_ne_zero _
    have hdeg : (Q - C (A*B)).natDegree ≤ k+1 := by
      apply le_trans (Polynomial.natDegree_sub_le _ _)
      simp only [natDegree_C, max_eq_left (Nat.zero_le _)]
      apply le_trans (Polynomial.natDegree_mul_le)
      have hl : (C (B-A)*X+C B : ℚ[X]).natDegree ≤ 1 := by
        apply le_trans (Polynomial.natDegree_add_le _ _)
        simp only [natDegree_C, max_eq_left (Nat.zero_le _)]
        exact le_trans Polynomial.natDegree_mul_le (by simp)
      omega
    rw [hG, hH, Polynomial.natDegree_mul (by simp) (mul_ne_zero hn hz),
      Polynomial.natDegree_mul hn hz] at hdeg
    simp only [Polynomial.natDegree_X_sub_C] at hdeg
    omega
  · intro x hx
    have hh := congrArg (Polynomial.eval x) hG
    rw [hH] at hh
    simp [Q] at hh
    change H.eval x + A*B/(x*(x+1)) =
      ((B-A)*x+B)*P.eval x/(x*(x+1))
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hx1 : x+1 ≠ 0 := by positivity
    field_simp
    nlinarith [hh]

theorem no_aligned_polynomial {ι : Type*} (S : Finset ι) (x w : ι → ℚ)
    (k : ℕ) (hk : 0 < k) (P : ℚ[X])
    (hd : P.natDegree ≤ k) (hA : 0 < P.eval 0)
    (hAB : P.eval 0 ≤ P.eval (-1))
    (hx : ∀ i ∈ S, 0 < x i)
    (hm : ∀ j < k, ∑ i ∈ S, w i * x i ^ j = 0)
    (hr : ∑ i ∈ S, w i / (x i*(x i+1)) = 0)
    (hs : ∀ i ∈ S, 0 ≤ w i * P.eval (x i))
    (hstrict : ∃ i ∈ S, 0 < w i * P.eval (x i)) : False := by
  obtain ⟨H,hdH,hH⟩ := sign_certificate P k hk hd hA hAB
  have hz := weighted_poly_zero S x w k H hdH hm
  let A := P.eval 0
  let B := P.eval (-1)
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have he : (∑ i ∈ S, w i * (H.eval (x i) + A*B/(x i*(x i+1)))) = 0 := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hz, zero_add]
    have hh : (∑ i ∈ S, w i * (A*B/(x i*(x i+1)))) =
      (A*B) * ∑ i ∈ S, w i/(x i*(x i+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      ring
    simp only [mul_add] at hh hr
    rw [hh,hr,mul_zero]
  have hnon : ∀ i ∈ S, 0 ≤ w i * (H.eval (x i) + A*B/(x i*(x i+1))) := by
    intro i hi
    rw [hH (x i) (hx i hi)]
    rw [← mul_div_assoc]
    change 0 ≤ w i * (((B-A)*x i+B)*P.eval (x i))/(x i*(x i+1))
    have hc : 0 ≤ (B-A)*x i+B := by
      have hba : 0 ≤ B-A := sub_nonneg.mpr hAB
      have := hx i hi
      positivity
    rw [show w i * (((B-A)*x i+B)*P.eval (x i)) =
      ((B-A)*x i+B)*(w i*P.eval (x i)) by ring]
    exact div_nonneg (mul_nonneg hc (hs i hi)) (by have := hx i hi; positivity)
  obtain ⟨i,hi,hsi⟩ := hstrict
  have hp : 0 < w i * (H.eval (x i) + A*B/(x i*(x i+1))) := by
    rw [hH (x i) (hx i hi)]
    rw [← mul_div_assoc]
    change 0 < w i * (((B-A)*x i+B)*P.eval (x i))/(x i*(x i+1))
    have hc : 0 < (B-A)*x i+B := by
      have hba : 0 ≤ B-A := sub_nonneg.mpr hAB
      have := hx i hi
      positivity
    rw [show w i * (((B-A)*x i+B)*P.eval (x i)) =
      ((B-A)*x i+B)*(w i*P.eval (x i)) by ring]
    exact div_pos (mul_pos hc hsi) (by have := hx i hi; positivity)
  have hpos := Finset.sum_pos' hnon ⟨i,hi,hp⟩
  linarith

theorem no_separated_signs {ι σ : Type*} (S : Finset ι) (R : Finset σ)
    (x w : ι → ℚ) (r : σ → ℚ) (k : ℕ) (hk : 0 < k)
    (hc : R.card ≤ k) (hpos : ∀ j ∈ R, 0 < r j)
    (hx : ∀ i ∈ S, 0 < x i)
    (hm : ∀ j < k, ∑ i ∈ S, w i * x i ^ j = 0)
    (hr : ∑ i ∈ S, w i / (x i*(x i+1)) = 0)
    (hs : ∀ i ∈ S, 0 ≤ w i * ∏ j ∈ R, (r j - x i))
    (hstrict : ∃ i ∈ S, 0 < w i * ∏ j ∈ R, (r j - x i)) : False := by
  let P : ℚ[X] := ∏ j ∈ R, (C (r j) - X)
  have he (t : ℚ) : P.eval t = ∏ j ∈ R, (r j - t) := by
    simp [P, Polynomial.eval_prod]
  have hd : P.natDegree ≤ k := by
    apply le_trans (Polynomial.natDegree_prod_le _ _)
    calc
      ∑ j ∈ R, (C (r j) - X : ℚ[X]).natDegree ≤ ∑ _j ∈ R, 1 := by
        apply Finset.sum_le_sum
        intro j hj
        exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
      _ ≤ k := by simpa using hc
  apply no_aligned_polynomial S x w k hk P hd
  · rw [he]
    simp only [sub_zero]
    exact Finset.prod_pos hpos
  · rw [he,he]
    have haux : ∀ T : Finset σ, (∀ j ∈ T, 0 < r j) →
        (∏ j ∈ T, (r j - (0:ℚ))) ≤ ∏ j ∈ T, (r j - (-1:ℚ)) := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | @insert j T hj ih =>
        intro hp
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        have hpj := hp j (Finset.mem_insert_self j T)
        have hpT : ∀ l ∈ T, 0 < r l := fun l hl => hp l (Finset.mem_insert_of_mem hl)
        apply mul_le_mul (by linarith) (ih hpT)
        · apply Finset.prod_nonneg
          intro l hl
          simpa using le_of_lt (hpT l hl)
        · linarith
    exact haux R hpos
  · exact hx
  · exact hm
  · exact hr
  · simpa only [he] using hs
  · simpa only [he] using hstrict

end GeneralFlipVariation
#print axioms GeneralFlipVariation.no_separated_signs
#print axioms GeneralFlipVariation.no_aligned_polynomial
