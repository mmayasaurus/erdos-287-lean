import XingReciprocalLogDerivative
namespace Erdos287
open scoped BigOperators
open Polynomial
noncomputable section
/-- If the monic products differ by a nonzero constant, their reciprocal
masses are strictly ordered at every positive translation. -/
theorem xing_constant_product_difference (S T:Finset ℤ) (c L:ℚ)
    (hL:0<L) (hS:∀ x∈S,0≤x) (hT:∀ x∈T,0≤x)
    (hne:T.Nonempty)
    (hpoly:xingShiftProduct S=xingShiftProduct T+C c):
    ((∑ x∈S,(1:ℚ)/(L+x))-(∑ x∈T,(1:ℚ)/(L+x))) *
       (xingShiftProduct S).eval L = -c*(∑ x∈T,(1:ℚ)/(L+x)):=by
  let a:=∑ x∈S,(1:ℚ)/(L+x)
  let b:=∑ x∈T,(1:ℚ)/(L+x)
  have hs:=xing_shift_product_log_derivative S L hL hS
  have ht:=xing_shift_product_log_derivative T L hL hT
  have he:=congrArg (Polynomial.eval L) hpoly
  simp only [Polynomial.eval_add,Polynomial.eval_C] at he
  have hd:=congrArg (fun p:Polynomial ℚ=>p.derivative.eval L) hpoly
  simp only [Polynomial.derivative_add,Polynomial.derivative_C,add_zero] at hd
  rw [hs,ht] at hd
  change (a-b)*(xingShiftProduct S).eval L= -c*b
  change (xingShiftProduct S).eval L*a=(xingShiftProduct T).eval L*b at hd
  rw [mul_comm (a-b),mul_sub,hd,he]
  ring
theorem xing_constant_product_difference_sign (S T:Finset ℤ) (c L:ℚ)
    (hL:0<L) (hS:∀ x∈S,0≤x) (hT:∀ x∈T,0≤x)
    (hne:T.Nonempty)
    (hpoly:xingShiftProduct S=xingShiftProduct T+C c)
    (hc:c<0):
    (∑ x∈T,(1:ℚ)/(L+x))<∑ x∈S,(1:ℚ)/(L+x):=by
  have h:=xing_constant_product_difference S T c L hL hS hT hne hpoly
  have hp:=xing_shift_product_positive S L hL hS
  have hb:0<∑ x∈T,(1:ℚ)/(L+x):=by
    apply Finset.sum_pos
    · intro x hx
      have hh:(0:ℚ)≤x:=by exact_mod_cast hT x hx
      positivity
    · exact hne
  have hpos:0<((∑ x∈S,(1:ℚ)/(L+x))-(∑ x∈T,(1:ℚ)/(L+x)))*(xingShiftProduct S).eval L:=by
    rw [h]
    exact mul_pos (neg_pos.mpr hc) hb
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hp).mp hpos)
#print axioms xing_constant_product_difference
#print axioms xing_constant_product_difference_sign
end
end Erdos287
