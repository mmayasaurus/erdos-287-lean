import SparseReserveFineMass
open scoped BigOperators
namespace Erdos287
/-- The difference of two reciprocal pair differences of equal
distance d and starts separated by h is a positive cubic-scale
quantity. This is the second finite difference of inverse mass. -/
theorem equal_gap_pair_difference_formula (x y d:ℚ)
    (hx:0<x) (hy:x<y) (hd:0<d):
    ((1/x-1/(x+d))-(1/y-1/(y+d))) =
      d*(y-x)*(x+y+d)/(x*(x+d)*y*(y+d)) := by
  have hy0:0<y:=hx.trans hy
  field_simp [ne_of_gt hx,ne_of_gt hy0,ne_of_gt (add_pos hx hd),ne_of_gt (add_pos hy0 hd)]
  ring
theorem equal_gap_pair_difference_bounds (a M d h x y:ℕ)
    (ha:0<a) (hM:0<M) (hd:0<d) (hh:0<h)
    (hx:a≤x) (hy:x+h≤y) (hM':y+d≤M) (hgap:y-x≤h):
    (d:ℚ)*h*a/(M:ℚ)^4≤((1/(x:ℚ)-1/((x:ℚ)+d))-(1/(y:ℚ)-1/((y:ℚ)+d))) ∧
    ((1/(x:ℚ)-1/((x:ℚ)+d))-(1/(y:ℚ)-1/((y:ℚ)+d)))≤
      2*(d:ℚ)*h*M/(a:ℚ)^4 := by
  have hx0:0<(x:ℚ):=by exact_mod_cast ha.trans_le hx
  have hy0:0<(y:ℚ):=by exact_mod_cast (show 0<y by omega)
  have hxy:(x:ℚ)<y:=by exact_mod_cast (show x<y by omega)
  have hd0:0<(d:ℚ):=by exact_mod_cast hd
  have hh0:0<(h:ℚ):=by exact_mod_cast hh
  have ha0:0<(a:ℚ):=by exact_mod_cast ha
  have hM0:0<(M:ℚ):=by exact_mod_cast hM
  have hxR:(a:ℚ)≤x:=by exact_mod_cast hx
  have hyR:(x:ℚ)+h≤y:=by exact_mod_cast hy
  have hgapR:(y:ℚ)-x≤h:=by
    have h:(y:ℚ)≤(x:ℚ)+h:=by exact_mod_cast (show y≤x+h by omega)
    linarith
  have hMR:(y:ℚ)+d≤M:=by exact_mod_cast hM'
  have hsep:(y:ℚ)-x=h:=by linarith
  rw [equal_gap_pair_difference_formula _ _ _ hx0 hxy hd0,hsep]
  have hprodlo:(a:ℚ)^4≤(x:ℚ)*(x+d)*y*(y+d):=by
    have h1:(a:ℚ)*a≤(x:ℚ)*(x+d):=mul_le_mul hxR (by linarith) ha0.le hx0.le
    have h2:(a:ℚ)*a≤(y:ℚ)*(y+d):=mul_le_mul (by linarith) (by linarith) ha0.le hy0.le
    nlinarith only [mul_le_mul h1 h2 (show 0≤(a:ℚ)*a by positivity) (show 0≤(x:ℚ)*(x+d) by positivity)]
  have hprodhi:(x:ℚ)*(x+d)*y*(y+d)≤(M:ℚ)^4:=by
    have h1:(x:ℚ)*(x+d)≤(M:ℚ)*M:=mul_le_mul (by linarith) (by linarith) (by positivity) hM0.le
    have h2:(y:ℚ)*(y+d)≤(M:ℚ)*M:=mul_le_mul (by linarith) hMR (by positivity) hM0.le
    nlinarith only [mul_le_mul h1 h2 (show 0≤(y:ℚ)*(y+d) by positivity) (show 0≤(M:ℚ)*M by positivity)]
  have hnumlo:(d:ℚ)*h*a≤(d:ℚ)*h*(x+y+d):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hnumhi:(d:ℚ)*h*(x+y+d)≤2*(d:ℚ)*h*M:=by
    have h:=mul_le_mul_of_nonneg_left (show (x:ℚ)+y+d≤2*M by linarith) (show 0≤(d:ℚ)*h by positivity)
    nlinarith only [h]
  constructor
  · exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hprodhi).trans (div_le_div_of_nonneg_right hnumlo (by positivity))
  · exact (div_le_div_of_nonneg_right hnumhi (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hprodlo)
#print axioms equal_gap_pair_difference_formula
#print axioms equal_gap_pair_difference_bounds
end Erdos287
