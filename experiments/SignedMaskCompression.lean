import Mathlib.Tactic
/-! A row consisting of two complementary masks admits exact parity
compression, whether or not its coordinates appear in other rows. -/
theorem signed_mask_compression {ι : Type*} (u x : ι→Bool) (a : ι) :
    (x=u ∨ x=fun i=> !u i) ↔
      ∀ i, Bool.xor (x a) (x i)=Bool.xor (u a) (u i) := by
  have hf : ∀ A B C D : Bool, (A ^^ B)=(C ^^ D) → A=C → B=D := by decide
  have hg : ∀ A B C D : Bool, (A ^^ B)=(C ^^ D) → A≠C → B= !D := by decide
  have hn : ∀ A B : Bool, (!A ^^ !B)=(A ^^ B) := by decide
  constructor
  · rintro (rfl|rfl) i
    · rfl
    · exact hn (u a) (u i)
  · intro h
    by_cases ha : x a=u a
    · left
      funext i
      exact hf (x a) (x i) (u a) (u i) (h i) ha
    · right
      funext i
      exact hg (x a) (x i) (u a) (u i) (h i) ha
#print axioms signed_mask_compression
/-- An inconsistent signed cycle need not have odd length: an odd
number of disequality edges is enough. -/
theorem signed_cycle_even_length {n : ℕ} (x : Fin n→Bool) (f : Equiv.Perm (Fin n))
    (b : Fin n→Bool) (h : ∀ i,Bool.xor (x i) (x (f i))=b i) :
    (∑ i, if b i then (1:ℕ) else 0)%2=0 := by
  let y : Fin n→ℕ := fun i=>if x i then 1 else 0
  have hh (i : Fin n) : (if b i then (1:ℕ) else 0) + 2*(if x i && x (f i) then 1 else 0) = y i+y (f i) := by
    have hf : ∀ a c d : Bool, (a ^^ c)=d →
      (if d then (1:ℕ) else 0)+2*(if a&&c then 1 else 0)=
      (if a then 1 else 0)+(if c then 1 else 0) := by decide
    exact hf (x i) (x (f i)) (b i) (h i)
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>hh i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,Equiv.sum_comp f y] at hs
  omega
#print axioms signed_cycle_even_length
/-- Complementary modular witnesses imply the central target. -/
theorem complement_central_target {G : Type*} [AddCommGroup G] {ι : Type*} [Fintype ι]
    (w : ι→G) (x : ι→Bool) (t : G)
    (h1 : ∑ i, (if x i then w i else 0)=t)
    (h2 : ∑ i, (if !x i then w i else 0)=t) :
    t+t=∑ i,w i := by
  calc
    t+t = (∑ i, if x i then w i else 0)+(∑ i, if !x i then w i else 0) := by rw [h1,h2]
    _ = ∑ i,w i := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      cases x i <;> simp
#print axioms complement_central_target
/-- Exact integer reconstruction of a bounded signed modular numerator. -/
theorem signed_height_zero (p n H : ℤ) (hp : 0<p) (hH : H<p)
    (hl : -H≤n) (hu : n≤H) (hd : p∣n) : n=0 := by
  obtain ⟨k,hk⟩ := hd
  by_cases h : k=0
  · simp_all
  · have hk' : k≤-1 ∨ 1≤k := by omega
    rcases hk' with hneg|hpos
    · have he := mul_le_mul_of_nonneg_left hneg (le_of_lt hp)
      nlinarith
    · have he := mul_le_mul_of_nonneg_left hpos (le_of_lt hp)
      nlinarith
#print axioms signed_height_zero
