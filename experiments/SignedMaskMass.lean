import SignedMaskCompression
open scoped BigOperators
/-- The anchored parity component has two exact rational mass values.
This holds even when different row constraints share auxiliary sites. -/
theorem signed_mask_mass {ι : Type*} [Fintype ι] (w : ι→ℚ)
    (u x : ι→Bool) (a : ι)
    (h : ∀ i, Bool.xor (x a) (x i)=Bool.xor (u a) (u i)) :
    (∑ i,if x i then w i else 0) =
      (if x a=u a then (∑ i,if u i then w i else 0)
       else (∑ i,if !u i then w i else 0)) := by
  rcases (signed_mask_compression u x a).mpr h with he|he
  · subst x
    simp
  · rw [he]
    have hn : (!u a)≠u a := by cases h : u a <;> simp [h]
    simp only [hn,ite_false]
#print axioms signed_mask_mass
/-- Complementary local masks can be distinct yet have identical actual
mass if the exact signed contribution is zero. -/
theorem complementary_mass_from_height (A B p H : ℤ)
    (hp : 0<p) (hH : H<p) (hL : -H≤A-B) (hU : A-B≤H)
    (hm : p∣A-B) : A=B := by
  have h := signed_height_zero p (A-B) H hp hH hL hU hm
  omega
#print axioms complementary_mass_from_height
