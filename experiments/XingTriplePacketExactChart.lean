import XingHomogeneousInterval
import XingTwoCrossingExactChart
namespace Erdos287
open Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
def threeCrossA : Finset ℤ := {350,448,126,286,112,624}
def threeCrossB : Finset ℤ := {390,396,104,550,130,352}
def threeCrossPoly (x:ℚ):ℚ := (-17996327263520686080000)*x^0 + (34333875249685659648000)*x^1 + (1135184605510690775040)*x^2 + (15454122159179718144)*x^3 + (112725951505218080)*x^4 + (475109837686304)*x^5 + (1144622354144)*x^6 + (1355628160)*x^7 + (117242)*x^8 + (-1378)*x^9 + (-1)*x^10
theorem xing_three_cross_poly_identity (x:ℚ):
    (xingPacketWronskian threeCrossA threeCrossB).eval x=24*threeCrossPoly x:=by
  norm_num [xingPacketWronskian,xingShiftProduct,threeCrossA,threeCrossB,Finset.prod_insert,
    Polynomial.derivative_mul,Polynomial.C_ofNat,Polynomial.eval_add,Polynomial.eval_sub,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,threeCrossPoly]
  ring
theorem xing_three_cross_middle_positive (x:ℚ) (h1:1≤x) (h2:x≤1101):
    0<threeCrossPoly x:=by
  by_cases he:x=1101
  · subst x
    norm_num [threeCrossPoly]
  have hlt:x<1101:=lt_of_le_of_ne h2 he
  let t:ℚ:=(x-1)/(1101-x)
  have ht:0≤t:=div_nonneg (sub_nonneg.mpr h1) (by linarith)
  have ht1:0<1+t:=by linarith
  have hx:x=(1+1101*t)/(1+t):=by
    dsimp [t]
    field_simp
    <;> ring
  have hid:(1+t)^10*threeCrossPoly ((1+1101*t)/(1+t))=
      (17488299916042165063735)*t^0 + (40491049123919137164883350)*t^1 + (1794128464771118590594432075)*t^2 + (34073392350326965131411304200)*t^3 + (360221039290420068464621848350)*t^4 + (2317434283053124857444202657220)*t^5 + (9300518743668599938937582880350)*t^6 + (22780122884938364929612591912200)*t^7 + (31199683356460632516948478524075)*t^8 + (18337871494856230205368273651350)*t^9 + (13582800774447317710201659735)*t^10:=by
    unfold threeCrossPoly
    field_simp [ne_of_gt ht1]
    <;> ring
  rw [←hx] at hid
  have hpos:0<(1+t)^10*threeCrossPoly x:=by rw [hid];positivity
  exact (mul_pos_iff_of_pos_left (pow_pos ht1 _)).mp hpos
theorem xing_three_cross_tail_negative (x:ℚ) (h:1102≤x):
    threeCrossPoly x<0:=by
  let t:=x-1102
  have ht:0≤t:=sub_nonneg.mpr h
  have hid:threeCrossPoly x=-((3074943781428912386628411392)*t^0 + (16768502319348967047415267328)*t^1 + (111083789957092524883475456)*t^2 + (326584974831043803696640)*t^3 + (559104239011723475936)*t^4 + (614212346270421024)*t^5 + (449022431881888)*t^6 + (218447704960)*t^7 + (68197942)*t^8 + (12398)*t^9 + (1)*t^10):=by
    unfold threeCrossPoly
    dsimp [t]
    ring
  rw [hid]
  apply neg_neg_of_pos
  positivity
theorem xing_three_cross_exact_integer_chart (n:ℕ):
    (twoCrossMass threeCrossA n<twoCrossMass threeCrossB n ↔ n=0∨1102≤n)∧
    (twoCrossMass threeCrossB n<twoCrossMass threeCrossA n ↔ 1≤n∧n≤1101):=by
  by_cases hn:n=0
  · subst n
    have h:twoCrossMass threeCrossA 0<twoCrossMass threeCrossB 0:=by norm_num [twoCrossMass,threeCrossA,threeCrossB,Finset.sum_insert]
    simp [h,not_lt_of_gt h]
  have hnp:0<(n:ℚ):=by exact_mod_cast Nat.pos_of_ne_zero hn
  have hprod:0<(xingShiftProduct threeCrossA).eval (n:ℚ)*(xingShiftProduct threeCrossB).eval (n:ℚ):=
    mul_pos (xing_shift_product_positive threeCrossA n hnp (by decide))
      (xing_shift_product_positive threeCrossB n hnp (by decide))
  have hid:=xing_packet_wronskian_identity threeCrossA threeCrossB n hnp (by decide) (by decide)
  rw [xing_three_cross_poly_identity] at hid
  change 24*threeCrossPoly n=(twoCrossMass threeCrossA n-twoCrossMass threeCrossB n)*_ at hid
  by_cases h:n≤1101
  · have hp:=xing_three_cross_middle_positive (n:ℚ) (by exact_mod_cast (show 1≤n by omega)) (by exact_mod_cast h)
    have hp':0<(twoCrossMass threeCrossA n-twoCrossMass threeCrossB n)*((xingShiftProduct threeCrossA).eval (n:ℚ)*(xingShiftProduct threeCrossB).eval (n:ℚ)):=by rw [←hid];linarith
    have hs:=sub_pos.mp ((mul_pos_iff_of_pos_right hprod).mp hp')
    simp [hn,show ¬1102≤n by omega,show 1≤n by omega,h,hs,not_lt_of_gt hs]
  · have hn2:1102≤n:=by omega
    have hp:=xing_three_cross_tail_negative (n:ℚ) (by exact_mod_cast hn2)
    have hp':(twoCrossMass threeCrossA n-twoCrossMass threeCrossB n)*((xingShiftProduct threeCrossA).eval (n:ℚ)*(xingShiftProduct threeCrossB).eval (n:ℚ))<0:=by rw [←hid];linarith
    have hs:twoCrossMass threeCrossA n<twoCrossMass threeCrossB n:=by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hh) hprod.le)) hp'
    simp [hn,hn2,h,hs,not_lt_of_gt hs]
#print axioms xing_three_cross_poly_identity
#print axioms xing_three_cross_middle_positive
#print axioms xing_three_cross_tail_negative
#print axioms xing_three_cross_exact_integer_chart
end
end Erdos287
