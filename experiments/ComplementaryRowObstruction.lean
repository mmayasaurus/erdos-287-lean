import SignedMaskCompression
import SignedThreeCofactorRatio
/-- If a three-cofactor row with one-vs-two complementary choices
has bounded signed height, the modular collision is an exact equality.
The interval ratio at most two forbids it. -/
theorem three_row_bounded_height_obstruction (u v w : ℚ) (A B p H C : ℤ)
    (hu : 0<u) (hv : u<v) (hw : v<w) (hr : w≤2*u)
    (hp : 0<p) (hH : H<p) (hl : -H≤A-B) (hh : A-B≤H)
    (hdiv : p∣A-B) (hC : 0<C)
    (hA : (A:ℚ)=(C:ℚ)*(1/u)) (hB : (B:ℚ)=(C:ℚ)*(1/v+1/w)) : False := by
  have he : A=B := by
    have ht := signed_height_zero p (A-B) H hp hH hl hh hdiv
    omega
  have hc : (C:ℚ)≠0 := by exact_mod_cast (ne_of_gt hC)
  have he' : (C:ℚ)*(1/u)=(C:ℚ)*(1/v+1/w) := by rw [←hA,←hB,he]
  exact three_cofactor_no_equal_mass u v w hu hv hw hr (mul_left_cancel₀ hc he')
#print axioms three_row_bounded_height_obstruction
