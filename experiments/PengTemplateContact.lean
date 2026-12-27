import Mathlib.Tactic
namespace Erdos287

/-- Exact finite uniqueness of all nearby contacts inside Peng's
fixed linear-form template. Once n exceeds the cofactor/contact
budget, both the leading slopes and the constant offsets must match. -/
theorem peng_template_close_contact (A B u v n K H:ℤ)
    (hu:0≤u∧u≤K) (hv:0≤v∧v≤K) (hn:2*K+H<n)
    (hH:0≤H) (h:|u*(A*n+1)-v*(B*n+1)|≤H):
    u*A=v*B ∧ |u-v|≤H:=by
  have hn0:0<n:=by linarith [hu.1,hu.2]
  have h' := abs_le.mp h
  have heq:u*(A*n+1)-v*(B*n+1)=n*(u*A-v*B)+(u-v):=by ring
  rw [heq] at h'
  have h0:u*A-v*B=0:=by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hh|hh
    · have hl:u*A-v*B≤ -1:=by omega
      have hm:=mul_le_mul_of_nonneg_left hl hn0.le
      linarith [h'.1,hu.1,hu.2,hv.1,hv.2]
    · have hl:1≤u*A-v*B:=by omega
      have hm:=mul_le_mul_of_nonneg_left hl hn0.le
      linarith [h'.2,hu.1,hu.2,hv.1,hv.2]
  refine ⟨by linarith,?_⟩
  rw [h0, mul_zero,zero_add] at h'
  exact abs_le.mpr h'

/-- With a_i A_i=a_j A_j=D, the oriented positive gap h
has unique rational cofactor pair, expressed without division. -/
theorem peng_template_cofactor_identity (A B u v n K H a b D h:ℤ)
    (hu:0≤u∧u≤K) (hv:0≤v∧v≤K) (hn:2*K+H<n) (hH:0≤H)
    (ha:a*A=D) (hb:b*B=D) (hD:0<D)
    (hc:u*(A*n+1)-v*(B*n+1)=h) (habs:|h|≤H):
    u*(a-b)=h*a ∧ v*(a-b)=h*b:=by
  have hh:|u*(A*n+1)-v*(B*n+1)|≤H:=by rwa [hc]
  have he:=peng_template_close_contact A B u v n K H hu hv hn hH hh
  have huv:u-v=h:=by nlinarith [congrArg (fun x:ℤ=>n*x) he.1]
  have hs:u*b=v*a:=by
    have hp:D*(u*b-v*a)=0:=by
      calc
        D*(u*b-v*a)=(a*A)*(u*b)-(b*B)*(v*a):=by rw [ha,hb];ring
        _=a*b*(u*A-v*B):=by ring
        _=0:=by rw [he.1,sub_self,mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (ne_of_gt hD))
  constructor <;> nlinarith [congrArg (fun x:ℤ=>x*a) huv,congrArg (fun x:ℤ=>x*b) huv]
#print axioms peng_template_close_contact
#print axioms peng_template_cofactor_identity
end Erdos287
