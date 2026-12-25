import SignedMaskMass
open scoped BigOperators
/-! Two complementary masks are compressed by the signed imbalance.
No division or rational reconstruction is necessary to test a target. -/
theorem complement_target_square_iff (B D C A : ℤ) :
    (D=B+A ∨ D=B+(C-A)) ↔ (2*(D-B)-C)^2=(2*A-C)^2 := by
  constructor
  · rintro (h|h) <;> rw [h] <;> ring
  · intro h
    have hf : (2*(D-B)-C-(2*A-C))*(2*(D-B)-C+(2*A-C))=0 := by nlinarith
    rcases mul_eq_zero.mp hf with h|h
    · left; omega
    · right; omega
#print axioms complement_target_square_iff
theorem complement_weight_sum {ι : Type*} [Fintype ι] (w : ι→ℤ) (v : ι→Bool) :
    (∑ i,if v i then w i else 0)+(∑ i,if !v i then w i else 0)=∑ i,w i := by
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _=>by cases v i <;> simp)
theorem signed_component_target_square {ι : Type*} [Fintype ι] (w : ι→ℤ) (v : ι→Bool)
    (a : ι) (B D : ℤ) :
    (∃ x : ι→Bool,(∀ i,Bool.xor (x a) (x i)=Bool.xor (v a) (v i)) ∧
      D=B+∑ i,if x i then w i else 0) ↔
    (2*(D-B)-∑ i,w i)^2=(2*(∑ i,if v i then w i else 0)-∑ i,w i)^2 := by
  rw [←complement_target_square_iff]
  have hs := complement_weight_sum w v
  constructor
  · rintro ⟨x,hx,hd⟩
    rcases (signed_mask_compression v x a).mpr hx with he|he
    · left; simpa [he] using hd
    · right; rw [he] at hd; linarith
  · rintro (h|h)
    · exact ⟨v,(signed_mask_compression v v a).mp (Or.inl rfl),h⟩
    · refine ⟨fun i=> !v i,(signed_mask_compression v (fun i=> !v i) a).mp (Or.inr rfl),?_⟩
      linarith
#print axioms signed_component_target_square
