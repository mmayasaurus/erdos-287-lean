import XingTwoCrossingInterval
namespace Erdos287
open Polynomial
open scoped BigOperators
noncomputable section
def twoCrossPoly (x:ℚ):ℚ :=
  -4344584724480+8877300011008*x+206092038880*x^2+
  1682830656*x^3+5455468*x^4+4516*x^5-3*x^6
theorem xing_two_cross_poly_identity (x:ℚ):
    (xingPacketWronskian twoCrossA twoCrossB).eval x=4*twoCrossPoly x:=by
  rw [xing_two_crossing_wr]
  simp only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_neg,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
  unfold twoCrossPoly
  ring
theorem xing_two_cross_middle_positive (x:ℚ) (h1:1≤x) (h2:x≤2375):
    0<twoCrossPoly x:=by
  by_cases he:x=2375
  · subst x
    norm_num [twoCrossPoly]
  have hlt:x<2375:=lt_of_le_of_ne h2 he
  let t:ℚ:=(x-1)/(2375-x)
  have ht:0≤t:=div_nonneg (sub_nonneg.mpr h1) (by linarith)
  have ht1:0<1+t:=by linarith
  have hx:x=(1+2375*t)/(1+t):=by
    dsimp [t]
    field_simp
    <;> ring
  have hid:(1+t)^6*twoCrossPoly ((1+2375*t)/(1+t))=
      4740495616045+22093715179049850*t+1300544051204076971*t^2+
      27789454464631782156*t^3+249784312838567732595*t^4+
      760466366168504220378*t^5+154402747657122645*t^6:=by
    unfold twoCrossPoly
    field_simp [ne_of_gt ht1]
    <;> ring
  rw [←hx] at hid
  have hpos:0<(1+t)^6*twoCrossPoly x:=by rw [hid];positivity
  exact (mul_pos_iff_of_pos_left (pow_pos ht1 _)).mp hpos
theorem xing_two_cross_tail_negative (x:ℚ) (h:2376≤x):
    twoCrossPoly x<0:=by
  let t:=x-2376
  have ht:0≤t:=sub_nonneg.mpr h
  have hid:twoCrossPoly x=-
    (166168688969902080+321202362586350080*t+631422092451104*t^2+
      496328023872*t^3+194936372*t^4+38252*t^5+3*t^6):=by
    unfold twoCrossPoly
    dsimp [t]
    ring
  rw [hid]
  apply neg_neg_of_pos
  positivity
theorem xing_two_cross_exact_integer_chart (n:ℕ):
    (twoCrossMass twoCrossA n<twoCrossMass twoCrossB n ↔ n=0∨2376≤n)∧
    (twoCrossMass twoCrossB n<twoCrossMass twoCrossA n ↔ 1≤n∧n≤2375):=by
  by_cases hn:n=0
  · subst n
    have h:=xing_actual_two_crossings.1
    simp [h,not_lt_of_gt h]
  have hnp:0<(n:ℚ):=by exact_mod_cast Nat.pos_of_ne_zero hn
  have hprod:0<(xingShiftProduct twoCrossA).eval (n:ℚ)*(xingShiftProduct twoCrossB).eval (n:ℚ):=
    mul_pos (xing_shift_product_positive twoCrossA n hnp (by decide))
      (xing_shift_product_positive twoCrossB n hnp (by decide))
  have hid:=xing_packet_wronskian_identity twoCrossA twoCrossB n hnp (by decide) (by decide)
  rw [xing_two_cross_poly_identity] at hid
  change 4*twoCrossPoly n=(twoCrossMass twoCrossA n-twoCrossMass twoCrossB n)*_ at hid
  by_cases h:n≤2375
  · have hp:=xing_two_cross_middle_positive (n:ℚ) (by exact_mod_cast (show 1≤n by omega)) (by exact_mod_cast h)
    have hp':0<(twoCrossMass twoCrossA n-twoCrossMass twoCrossB n)*((xingShiftProduct twoCrossA).eval (n:ℚ)*(xingShiftProduct twoCrossB).eval (n:ℚ)):=by rw [←hid];linarith
    have hs:=sub_pos.mp ((mul_pos_iff_of_pos_right hprod).mp hp')
    simp [hn,show ¬2376≤n by omega,show 1≤n by omega,h,hs,not_lt_of_gt hs]
  · have hn2:2376≤n:=by omega
    have hp:=xing_two_cross_tail_negative (n:ℚ) (by exact_mod_cast hn2)
    have hp':(twoCrossMass twoCrossA n-twoCrossMass twoCrossB n)*((xingShiftProduct twoCrossA).eval (n:ℚ)*(xingShiftProduct twoCrossB).eval (n:ℚ))<0:=by rw [←hid];linarith
    have hs:twoCrossMass twoCrossA n<twoCrossMass twoCrossB n:=by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hh) hprod.le)) hp'
    simp [hn,hn2,h,hs,not_lt_of_gt hs]
#print axioms xing_two_cross_poly_identity
#print axioms xing_two_cross_middle_positive
#print axioms xing_two_cross_tail_negative
#print axioms xing_two_cross_exact_integer_chart
end
end Erdos287
