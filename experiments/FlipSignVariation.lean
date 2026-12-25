module
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- Exact interpolation error for the adjacent flip function at
three positive roots. The degree-two interpolant is explicitly given. -/
def signInterp3 (a b c x : ℚ) : ℚ :=
  (x^2-(a+b+c)*x+(a*b+a*c+b*c))/(a*b*c) -
  ((x+1)^2-(a+b+c+3)*(x+1)+((a+1)*(b+1)+(a+1)*(c+1)+(b+1)*(c+1)))/((a+1)*(b+1)*(c+1))

theorem signInterp3_identity (a b c x : ℚ) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hx : 0<x) :
    (1/x-1/(x+1))-signInterp3 a b c x =
      -((x-a)*(x-b)*(x-c))*(1/(x*a*b*c)-1/((x+1)*(a+1)*(b+1)*(c+1))) := by
  unfold signInterp3
  field_simp
  <;> ring

theorem signInterp3_factor_pos (a b c x : ℚ) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hx : 0<x) :
    0<1/(x*a*b*c)-1/((x+1)*(a+1)*(b+1)*(c+1)) := by
  apply sub_pos.mpr
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  simp only [one_mul]
  have hxa : x*a < (x+1)*(a+1) := by nlinarith
  have hxb : x*a*b<(x+1)*(a+1)*(b+1) := by
    have h1:=mul_lt_mul_of_pos_right hxa hb
    have h2:=mul_lt_mul_of_pos_left (show b<b+1 by linarith) (show 0<(x+1)*(a+1) by positivity)
    exact h1.trans h2
  have hxc : x*a*b*c<(x+1)*(a+1)*(b+1)*(c+1) := by
    have h1:=mul_lt_mul_of_pos_right hxb hc
    have h2:=mul_lt_mul_of_pos_left (show c<c+1 by linarith) (show 0<(x+1)*(a+1)*(b+1) by positivity)
    exact h1.trans h2
  exact hxc

theorem signInterp3_quadratic (a b c x : ℚ) :
    signInterp3 a b c x=
      signInterp3 a b c 0 +
      ((1-(a+b+c))/(a*b*c) - (-(a+b+c+1))/((a+1)*(b+1)*(c+1)) - 1/(a*b*c))*x+
      (1/(a*b*c)-1/((a+1)*(b+1)*(c+1)))*x^2 := by
  unfold signInterp3
  ring

/-- If the first two signed moments and signed count vanish, so does
the signed sum of the degree-two interpolant. -/
theorem signInterp3_annihilated (I : Finset ℕ) (x e : ℕ→ℚ) (a b c : ℚ)
    (h0 : ∑ i∈I,e i=0) (h1 : ∑ i∈I,e i*x i=0) (h2 : ∑ i∈I,e i*(x i)^2=0) :
    ∑ i∈I,e i*signInterp3 a b c (x i)=0 := by
  let A := signInterp3 a b c 0
  let B := ((1-(a+b+c))/(a*b*c) - (-(a+b+c+1))/((a+1)*(b+1)*(c+1)) - 1/(a*b*c))
  let C := 1/(a*b*c)-1/((a+1)*(b+1)*(c+1))
  have he : ∀ i∈I,e i*signInterp3 a b c (x i)=A*e i+B*(e i*x i)+C*(e i*(x i)^2) := by
    intro i hi
    rw [signInterp3_quadratic]
    dsimp [A,B,C]
    ring
  rw [Finset.sum_congr rfl he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,h0,h1,h2]
  ring

/-- A nonzero signed exchange with shared count and first two moments
and equal flip mass cannot align everywhere with a signed cubic.
Taking its roots in three sign-change gaps supplies such alignment. -/
theorem flip_sign_cubic_obstruction (I : Finset ℕ) (x e : ℕ→ℚ)
    (a b c σ : ℚ) (hI : I.Nonempty) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hσ : σ≠0) (hx : ∀ i∈I,0<x i)
    (h0 : ∑ i∈I,e i=0) (h1 : ∑ i∈I,e i*x i=0) (h2 : ∑ i∈I,e i*(x i)^2=0)
    (hm : ∑ i∈I,e i*(1/(x i)-1/(x i+1))=0)
    (hs : ∀ i∈I,0<σ*e i*((x i-a)*(x i-b)*(x i-c))) : False := by
  have hP:=signInterp3_annihilated I x e a b c h0 h1 h2
  have hz : ∑ i∈I,σ*e i*(signInterp3 a b c (x i)-(1/(x i)-1/(x i+1)))=0 := by
    calc
      _=σ*((∑ i∈I,e i*signInterp3 a b c (x i))-(∑ i∈I,e i*(1/(x i)-1/(x i+1)))) := by
        rw [mul_sub,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _=0 := by rw [hP,hm]; ring
  have hpos : 0<∑ i∈I,σ*e i*(signInterp3 a b c (x i)-(1/(x i)-1/(x i+1))) := by
    apply Finset.sum_pos _ hI
    intro i hi
    have hid:=signInterp3_identity a b c (x i) ha hb hc (hx i hi)
    have hf:=signInterp3_factor_pos a b c (x i) ha hb hc (hx i hi)
    have hp:=mul_pos (hs i hi) hf
    have he : signInterp3 a b c (x i)-(1/(x i)-1/(x i+1))=
        ((x i-a)*(x i-b)*(x i-c))*(1/(x i*a*b*c)-1/((x i+1)*(a+1)*(b+1)*(c+1))) := by linarith
    rw [he,←mul_assoc]
    exact hp
  rw [hz] at hpos
  exact (lt_irrefl _ hpos)

/-- Three positive cut points determine at most four alternating
blocks. An exchange aligned with those blocks gives the signed
cubic certificate without computing the interpolation roots. -/
theorem cubic_alternating_blocks (I : Finset ℕ) (x e : ℕ→ℚ)
    (a b c σ : ℚ) (hab : a<b) (hbc : b<c)
    (hs : ∀ i∈I, (x i<a ∧ σ*e i<0) ∨
        (a<x i ∧ x i<b ∧ 0<σ*e i) ∨
        (b<x i ∧ x i<c ∧ σ*e i<0) ∨
        (c<x i ∧ 0<σ*e i)) :
    ∀ i∈I,0<σ*e i*((x i-a)*(x i-b)*(x i-c)) := by
  intro i hi
  rcases hs i hi with h|h|h|h
  · have h1 : x i-a<0 := sub_neg.mpr h.1
    have h2 : x i-b<0 := sub_neg.mpr (h.1.trans hab)
    have h3 : x i-c<0 := sub_neg.mpr (h.1.trans (hab.trans hbc))
    exact mul_pos_of_neg_of_neg h.2 (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h1 h2) h3)
  · have h1 : 0<x i-a := sub_pos.mpr h.1
    have h2 : x i-b<0 := sub_neg.mpr h.2.1
    have h3 : x i-c<0 := sub_neg.mpr (h.2.1.trans hbc)
    exact mul_pos h.2.2 (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1 h2) h3)
  · have h1 : 0<x i-a := sub_pos.mpr (hab.trans h.1)
    have h2 : 0<x i-b := sub_pos.mpr h.1
    have h3 : x i-c<0 := sub_neg.mpr h.2.1
    exact mul_pos_of_neg_of_neg h.2.2 (mul_neg_of_pos_of_neg (mul_pos h1 h2) h3)
  · have h1 : 0<x i-a := sub_pos.mpr (hab.trans (hbc.trans h.1))
    have h2 : 0<x i-b := sub_pos.mpr (hbc.trans h.1)
    have h3 : 0<x i-c := sub_pos.mpr h.1
    exact mul_pos h.2 (mul_pos (mul_pos h1 h2) h3)

theorem flip_four_block_obstruction (I : Finset ℕ) (x e : ℕ→ℚ)
    (a b c σ : ℚ) (hI : I.Nonempty) (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hσ : σ≠0) (hx : ∀ i∈I,0<x i)
    (h0 : ∑ i∈I,e i=0) (h1 : ∑ i∈I,e i*x i=0) (h2 : ∑ i∈I,e i*(x i)^2=0)
    (hm : ∑ i∈I,e i*(1/(x i)-1/(x i+1))=0)
    (hs : ∀ i∈I, (x i<a ∧ σ*e i<0) ∨
        (a<x i ∧ x i<b ∧ 0<σ*e i) ∨
        (b<x i ∧ x i<c ∧ σ*e i<0) ∨
        (c<x i ∧ 0<σ*e i)) : False :=
  flip_sign_cubic_obstruction I x e a b c σ hI ha (ha.trans hab) (ha.trans (hab.trans hbc))
    hσ hx h0 h1 h2 hm (cubic_alternating_blocks I x e a b c σ hab hbc hs)

#print axioms flip_four_block_obstruction
#print axioms signInterp3_identity
#print axioms signInterp3_annihilated
#print axioms flip_sign_cubic_obstruction
end Erdos287
