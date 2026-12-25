import Mathlib.Tactic
/-! Two same-direction adjacent swaps have transformed weights d(d+1).
The prescribed transformed sum and reciprocal target determine their product,
and therefore impose an exact square-discriminant test. -/
theorem switch_product_discriminant (a b : ℕ) (S P : ℕ)
    (hs : a*(a+1)+b*(b+1)=S)
    (hp : a*(a+1)*(b*(b+1))=P) :
    ∃ z : ℤ, z^2 = (S : ℤ)^2 - 4*(P : ℤ) := by
  use (a:ℤ)*((a:ℤ)+1)-(b:ℤ)*((b:ℤ)+1)
  have hs' : (a:ℤ)*((a:ℤ)+1)+(b:ℤ)*((b:ℤ)+1)= (S:ℤ) := by exact_mod_cast hs
  have hp' : (a:ℤ)*((a:ℤ)+1)*((b:ℤ)*((b:ℤ)+1))=(P:ℤ) := by exact_mod_cast hp
  nlinarith [sq_nonneg ((a:ℤ)*((a:ℤ)+1)+(b:ℤ)*((b:ℤ)+1))]
theorem switch_mass_product (u v : ℚ) (hu : u ≠ 0) (hv : v ≠ 0)
    (S F : ℚ) (hs : u+v=S) (hm : 1/u+1/v=F) :
    F*(u*v)=S := by
  rw [← hm, ← hs]
  field_simp
  <;> ring
theorem no_square_between_consecutive (z : ℤ) (n : ℕ)
    (hlo : (n:ℤ)^2 < z^2) (hhi : z^2 < ((n:ℤ)+1)^2) : False := by
  by_cases hz : 0 ≤ z
  · have h : (n:ℤ)+1 ≤ z := by
      by_contra! hh
      have hh' : z ≤ (n:ℤ) := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hh') (add_nonneg hz (Int.natCast_nonneg n))]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ z+(n:ℤ)+1 by omega)]
  · have h : (n:ℤ)+1 ≤ -z := by
      by_contra! hh
      have hh' : -z ≤ (n:ℤ) := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hh') (show 0 ≤ -z+(n:ℤ) by omega)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ -z+(n:ℤ)+1 by omega)]
theorem transformed_pair_rejected (a b : ℕ)
    (ha : 0<a) (hb : 0<b)
    (hs : a*(a+1)+b*(b+1)=1488)
    (hm : (1:ℚ)/(a*(a+1):ℕ) + 1/(b*(b+1):ℕ) = 1488/100000) :
    False := by
  have hsQ : ((a*(a+1):ℕ):ℚ)+((b*(b+1):ℕ):ℚ)=1488 := by exact_mod_cast hs
  have hprod := switch_mass_product ((a*(a+1):ℕ):ℚ) ((b*(b+1):ℕ):ℚ)
    (by positivity) (by positivity) 1488 (1488/100000) hsQ hm
  have hpQ : ((a*(a+1):ℕ):ℚ)*((b*(b+1):ℕ):ℚ)=100000 := by linarith
  have hp : a*(a+1)*(b*(b+1))=100000 := by exact_mod_cast hpQ
  obtain ⟨z,hz⟩ := switch_product_discriminant a b 1488 100000 hs hp
  apply no_square_between_consecutive z 1346 <;> rw [hz] <;> norm_num
#print axioms transformed_pair_rejected
