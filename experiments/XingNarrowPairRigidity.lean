import XingSparseExchangeFrozen
namespace Erdos287
open scoped BigOperators
/-- Pair sums of reciprocals in a narrow enough interval have no
nontrivial collision. A distinct integer first moment would change
the sum by more than the quadratic remainder can compensate. Once
the first moments coincide, the product and hence the pair coincide. -/
theorem xing_narrow_pair_rigid (L W a b c d:ℕ)
    (hL:0<L) (ha:L≤a∧a≤L+W) (hb:L≤b∧b≤L+W)
    (hc:L≤c∧c≤L+W) (hd:L≤d∧d≤L+W)
    (hs:2*W^2<L)
    (he:(1:ℚ)/a+(1:ℚ)/b=(1:ℚ)/c+(1:ℚ)/d):
    (a=c∧b=d)∨(a=d∧b=c) := by
  have hLq:(0:ℚ)<L:=by exact_mod_cast hL
  have hWq:(0:ℚ)≤W:=by positivity
  have hA:(0:ℚ)<a:=by exact_mod_cast (show 0<a by omega)
  have hB:(0:ℚ)<b:=by exact_mod_cast (show 0<b by omega)
  have hC:(0:ℚ)<c:=by exact_mod_cast (show 0<c by omega)
  have hD:(0:ℚ)<d:=by exact_mod_cast (show 0<d by omega)
  let R:=fun x:ℕ=>((x:ℚ)-(L:ℚ))^2/(x:ℚ)
  have hR (x:ℕ) (hx:L≤x∧x≤L+W):0≤R x∧R x≤(W:ℚ)^2/L:=by
    have hxq:(0:ℚ)<x:=by exact_mod_cast (show 0<x by omega)
    have hl:(L:ℚ)≤x:=by exact_mod_cast hx.1
    have hh:(x:ℚ)≤(L:ℚ)+W:=by exact_mod_cast hx.2
    refine ⟨by dsimp [R];positivity,?_⟩
    dsimp [R]
    apply (div_le_div_iff₀ hxq hLq).mpr
    have hsq:((x:ℚ)-L)^2≤(W:ℚ)^2:=by nlinarith [mul_nonneg (show 0≤(W:ℚ)-((x:ℚ)-L) by linarith) (show 0≤(W:ℚ)+((x:ℚ)-L) by linarith)]
    exact (mul_le_mul_of_nonneg_right hsq hLq.le).trans (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
  have hid (x:ℕ) (hx:L≤x): (L:ℚ)^2/x=2*(L:ℚ)-(x:ℚ)+R x:=by
    have hxq:(0:ℚ)<x:=by exact_mod_cast (show 0<x by omega)
    dsimp [R]
    field_simp
    ring
  have hsum: (a:ℚ)+b-(c:ℚ)-d=R a+R b-R c-R d:=by
    have hh:=congrArg (fun q:ℚ=>(L:ℚ)^2*q) he
    simp only [mul_add,div_eq_mul_inv,one_mul] at hh
    have ha':(L:ℚ)^2*(a:ℚ)⁻¹=2*(L:ℚ)-(a:ℚ)+R a:=by simpa [div_eq_mul_inv] using hid a ha.1
    have hb':(L:ℚ)^2*(b:ℚ)⁻¹=2*(L:ℚ)-(b:ℚ)+R b:=by simpa [div_eq_mul_inv] using hid b hb.1
    have hc':(L:ℚ)^2*(c:ℚ)⁻¹=2*(L:ℚ)-(c:ℚ)+R c:=by simpa [div_eq_mul_inv] using hid c hc.1
    have hd':(L:ℚ)^2*(d:ℚ)⁻¹=2*(L:ℚ)-(d:ℚ)+R d:=by simpa [div_eq_mul_inv] using hid d hd.1
    rw [ha',hb',hc',hd'] at hh
    linarith
  have hsmall:2*((W:ℚ)^2/L)<1:=by
    have hsq:(2:ℚ)*W^2<L:=by exact_mod_cast hs
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ hLq).mpr (by simpa using hsq)
  have hsumNat:a+b=c+d:=by
    have hupper: (a:ℚ)+b-(c:ℚ)-d<1:=by linarith [(hR a ha).2,(hR b hb).2,(hR c hc).1,(hR d hd).1]
    have hlower: -1<(a:ℚ)+b-(c:ℚ)-d:=by linarith [(hR c hc).2,(hR d hd).2,(hR a ha).1,(hR b hb).1]
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · have h':(a:ℚ)+b+1≤(c:ℚ)+d:=by exact_mod_cast (show a+b+1≤c+d by omega)
      linarith
    · have h':(c:ℚ)+d+1≤(a:ℚ)+b:=by exact_mod_cast (show c+d+1≤a+b by omega)
      linarith
  have hsumq:(a:ℚ)+b=(c:ℚ)+d:=by exact_mod_cast hsumNat
  have hprodq:(a:ℚ)*b=(c:ℚ)*d:=by
    field_simp at he
    nlinarith [mul_pos hA hB,mul_pos hC hD]
  have hfac:((a:ℚ)-c)*((a:ℚ)-d)=0:=by
    nlinarith [congrArg (fun x:ℚ=>(a:ℚ)*x) hsumq]
  rcases mul_eq_zero.mp hfac with h|h
  · have hh:a=c:=by exact_mod_cast (sub_eq_zero.mp h)
    exact Or.inl ⟨hh,by omega⟩
  · have hh:a=d:=by exact_mod_cast (sub_eq_zero.mp h)
    exact Or.inr ⟨hh,by omega⟩
#print axioms xing_narrow_pair_rigid
end Erdos287
