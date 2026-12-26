import RunQuadraticPenalty
import AnchorLengthMargins
open scoped BigOperators
namespace Erdos287
/-- The new quantitative mass margin excludes a growing number of
near-boundary lengths whenever the specified prime-exception budget holds.
The adjacent lengths in this statement must remain gap-feasible. -/
theorem prime_run_nearby_lengths (a M A K H r t J : ℕ) (ys : List ℕ)
    (hx : Counterexample (a::ys))
    (hm : (a::ys).getLast (by simp)=M)
    (hM : 20≤M) (hH : 0 < H) (hA : 7*M < 10*A)
    (hB : A+4*H*K≤M)
    (E : Finset ℕ)
    (hE : ∀ u, (A/2≤u ∧ u≤M) → (∀ p,u≤p → p≤u+H → ¬p.Prime) → u∈E)
    (hbudget : r*H+2*E.card≤K*H) (ht : 4*t≤r)
    (hJ : 8*J*M < t*t) :
    (∀ j : ℕ,j≤J → a+(a::ys).length+j-1≤M → sizeMinMass a M ((a::ys).length+j)<1)
    ∧ (∀ j : ℕ,j≤J → j < (a::ys).length → M≤a+2*((a::ys).length-j-1) →
      1<sizeMaxMass a M ((a::ys).length-j)) := by
  have h := prime_run_mass_margin a M A K H r ys hx hm hM hH hA hB E hE hbudget
  have htri := run_triangle_lower r t ht
  have hspan := counterexample_endpoint_bounds a M ys hx hm
  have ha : 0 < a := by have := hx.2.1 a (by simp);omega
  have hlast : (a::ys)[ys.length]'(by simp)=M := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hs := gap_index_distance (a::ys) hx.2.2.1 0 ys.length (by omega) (by simp)
  rw [hlast] at hs
  simp only [List.getElem_cons_zero] at hs
  let D : ℚ := ((M-1:ℕ):ℚ)*((M-2:ℕ):ℚ)
  have hD : 0 < D := mul_pos (by exact_mod_cast (by omega : 0 < M-1)) (by exact_mod_cast (by omega : 0 < M-2))
  have hMq : 0 < (M:ℚ) := by exact_mod_cast (show 0 < M by omega)
  have haq : 0 < (a:ℚ) := by exact_mod_cast ha
  have hDle : D≤(M:ℚ)*M := by
    exact mul_le_mul (by exact_mod_cast (show M-1≤M by omega)) (by exact_mod_cast (show M-2≤M by omega)) (by positivity) hMq.le
  have htq : (8:ℚ)*J*M<(t:ℚ)*t := by exact_mod_cast hJ
  have htriQ : (t:ℚ)*t≤((∑ j : Fin r,min j.val (r-1-j.val):ℕ):ℚ) := by exact_mod_cast htri
  have hmargin (j:ℕ) (hj:j≤J) : (j:ℚ)/a<((∑ j : Fin r,min j.val (r-1-j.val):ℕ):ℚ)/D := by
    have h1 : (j:ℚ)*D≤(J:ℚ)*((M:ℚ)*M) := mul_le_mul (by exact_mod_cast hj) hDle hD.le (by positivity)
    have h2 : (M:ℚ)≤8*(a:ℚ) := by exact_mod_cast hspan.1.le
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0≤(J:ℚ)*M by positivity)
    have h4 := mul_lt_mul_of_pos_right htq haq
    have h5 := mul_le_mul_of_nonneg_right htriQ haq.le
    have h6 := mul_le_mul_of_nonneg_right h3 haq.le
    -- Direct comparison via j/a <= 8J/M and 8J/M < t²/M² <= triangle/D.
    have hfirst : (j:ℚ)/a≤(8:ℚ)*J/M := by
      apply (div_le_div_iff₀ haq hMq).mpr
      have h7 := mul_le_mul (show (j:ℚ)≤J by exact_mod_cast hj) h2 hMq.le (by positivity)
      nlinarith
    have hsecond : (8:ℚ)*J/M<(t:ℚ)*t/((M:ℚ)*M) := by
      apply (div_lt_div_iff₀ hMq (mul_pos hMq hMq)).mpr
      nlinarith [mul_lt_mul_of_pos_right htq hMq]
    have hthird : (t:ℚ)*t/((M:ℚ)*M)≤((∑ j : Fin r,min j.val (r-1-j.val):ℕ):ℚ)/D := by
      exact div_le_div_of_nonneg_right htriQ (by positivity) |>.trans
        (div_le_div_of_nonneg_left (by positivity) hD hDle)
    exact hfirst.trans_lt (hsecond.trans_le hthird)
  constructor
  · intro j hj hjlo
    have hi := min_mass_increment_bound a M (a::ys).length j ha (by simp) hjlo (by simp;omega)
    have hh := hmargin j hj
    change sizeMinMass a M (a::ys).length+_ / D≤1 ∧ _ at h
    linarith [h.1]
  · intro j hj hjlen hjhi
    have hi := max_mass_increment_bound a M ((a::ys).length-j) j ha (by omega) (by have hl : (a::ys).length=ys.length+1 := rfl; omega) hjhi
    rw [show (a::ys).length-j+j=(a::ys).length by omega] at hi
    have hh := hmargin j hj
    change _ ∧ 1+_ / D≤sizeMaxMass a M (a::ys).length at h
    linarith [h.2]
#print axioms prime_run_nearby_lengths
end Erdos287
