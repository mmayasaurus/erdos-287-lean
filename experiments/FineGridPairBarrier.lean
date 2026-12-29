import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- A single genuine positive reciprocal switch inside [1,M]
cannot start a complete grid of spacing smaller than 1/M². -/
theorem reciprocal_switch_floor (x y M:ℕ) (hx:0 < x) (hxy:x < y) (hy:y ≤ M) :
    (1:ℚ)/(M:ℚ)^2  ≤  1/(x:ℚ)-1/(y:ℚ) := by
  have hxR : 0 < (x:ℚ) := by exact_mod_cast hx
  have hyR : 0 < (y:ℚ) := by exact_mod_cast (show 0 < y by omega)
  have hmR : 0 < (M:ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hdiff : (1:ℚ) ≤ (y:ℚ)-x := by
    have h : (x:ℚ)+1 ≤ y := by exact_mod_cast (show x+1 ≤ y by omega)
    linarith
  have hprod : (x:ℚ)*y ≤ (M:ℚ)^2 := by
    have h1 : (x:ℚ) ≤ M := by exact_mod_cast (show x ≤ M by omega)
    have h2 : (y:ℚ) ≤ M := by exact_mod_cast hy
    nlinarith only [mul_le_mul h1 h2 hyR.le hmR.le]
  have hab : (1:ℚ)/x-1/y=((y:ℚ)-x)/((x:ℚ)*y) := by field_simp
  rw [hab]
  exact (one_div_le_one_div_of_le (by positivity) hprod).trans
    (div_le_div_of_nonneg_right hdiff (by positivity))

theorem no_microscopic_positive_switch_sum {I:Type*} (S:Finset I) (w:I→ℚ)
    (M:ℕ) (hM:0 < M) (hS:S.Nonempty)
    (hw:∀ i∈S,(1:ℚ)/(M:ℚ)^2 ≤ w i) :
    (1:ℚ)/(M:ℚ)^2 ≤ ∑ i∈S,w i := by
  obtain ⟨i,hi⟩:=hS
  have hnon : ∀ j∈S,0 ≤ w j := fun j hj => (by positivity : (0:ℚ) ≤ 1/(M:ℚ)^2).trans (hw j hj)
  exact (hw i hi).trans (Finset.single_le_sum hnon hi)

/-- Two opposing positive switches cancel to second order, creating
an exact much smaller positive correction with four distinct sites
when their spacings differ. -/
theorem balanced_reciprocal_switch (x h k:ℚ) (hx:0 < x) (hh:0 < h) (hk:0 < k) :
    0 < 1/x-1/(x+h)-1/(x+k)+1/(x+h+k) ∧
      1/x-1/(x+h)-1/(x+k)+1/(x+h+k)  ≤  2*h*k/x^3 := by
  have hpos1:0 < x+h:=by positivity
  have hpos2:0 < x+k:=by positivity
  have hpos3:0 < x+h+k:=by positivity
  let F:=1/x-1/(x+h)-1/(x+k)+1/(x+h+k)
  have hEq : F=h*k*(2*x+h+k)/(x*(x+h)*(x+k)*(x+h+k)) := by
    dsimp [F]
    field_simp
    <;> ring
  change 0 < F ∧ F ≤ _
  rw [hEq]
  constructor
  · positivity
  · apply (div_le_div_iff₀ (by positivity : 0 < x*(x+h)*(x+k)*(x+h+k)) (by positivity : 0 < x^3)).mpr
    have he : 2*h*k*(x*(x+h)*(x+k)*(x+h+k))-h*k*(2*x+h+k)*x^3 =
       h*k*(3*h*x^3+3*k*x^3+2*h^2*x^2+6*h*k*x^2+2*k^2*x^2+2*h^2*k*x+2*h*k^2*x) := by ring
    have hn : 0 ≤ h*k*(3*h*x^3+3*k*x^3+2*h^2*x^2+6*h*k*x^2+2*k^2*x^2+2*h^2*k*x+2*h*k^2*x) := by positivity
    linarith only [he,hn]

#print axioms reciprocal_switch_floor
#print axioms no_microscopic_positive_switch_sum
#print axioms balanced_reciprocal_switch
end Erdos287
