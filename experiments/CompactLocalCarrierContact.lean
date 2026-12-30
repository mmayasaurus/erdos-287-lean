import CompactContactQuadraticSpacing
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- For fixed cofactors, there cannot be two distinct contacts within
a short carrier interval once its lower endpoint is large. -/
theorem contact_local_unique (p q k l e f e' f' X Y:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hpq:p≠q) (hk:0<k) (hl:0<l)
    (hX:2≤X) (hY:Y<X*X)
    (he:X≤k*p^e) (he':X≤k*p^e') (hu:k*p^e≤Y) (hu':k*p^e'≤Y)
    (c:ℤ) (hc:c=1∨c= -1)
    (h1:(k:ℤ)*p^e-(l:ℤ)*q^f=c) (h2:(k:ℤ)*p^e'-(l:ℤ)*q^f'=c):
    e=e' := by
  have aux:∀ a b a' b':ℕ,a<a'→X≤k*p^a→k*p^a'≤Y→
      (k:ℤ)*p^a-(l:ℤ)*q^b=c→(k:ℤ)*p^a'-(l:ℤ)*q^b'=c→False:=by
    intro a b a' b' ha hL hU hA hB
    have hp':(p:ℤ)^a<(p:ℤ)^a':=by exact_mod_cast Nat.pow_lt_pow_right hp.one_lt ha
    have hb:b≤b':=by
      by_contra! hh
      have hq':(q:ℤ)^b'<(q:ℤ)^b:=by exact_mod_cast Nat.pow_lt_pow_right hq.one_lt hh
      have hk':(0:ℤ)<k:=by exact_mod_cast hk
      have hl':(0:ℤ)<l:=by exact_mod_cast hl
      nlinarith only [hA,hB,mul_pos hk' (sub_pos.mpr hp'),mul_pos hl' (sub_pos.mpr hq')]
    have hB':(k:ℤ)*p^(a+(a'-a))-(l:ℤ)*q^(b+(b'-b))=c:=by
      rwa [show a+(a'-a)=a' by omega,show b+(b'-b)=b' by omega]
    have hC:=contact_quadratic_spacing p q k l a b (a'-a) (b'-b) hp hq hpq hk hl (by omega) c hc hA hB'
    rw [show a+(a'-a)=a' by omega] at hC
    have hM:X*X≤(k*p^a)*(k*p^a):=Nat.mul_le_mul hL hL
    exact (not_le_of_gt hY) (hM.trans (hC.trans hU))
  rcases lt_trichotomy e e' with h|h|h
  · exact False.elim (aux e f e' f' h he hu' h1 h2)
  · exact h
  · exact False.elim (aux e' f' e f h he' hu h2 h1)
#print axioms contact_local_unique
end Erdos287.FreeLayerLift
