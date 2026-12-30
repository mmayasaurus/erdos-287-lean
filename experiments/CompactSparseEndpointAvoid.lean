import CompactSparsePowerContacts
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- A fixed contact equation excludes at most one endpoint exponent
in a bounded block, once the endpoints are large. -/
theorem power_contact_block_unique (p q k l K E F:ℕ) (hp:p.Prime) (hq:q.Prime) (hpq:p≠q)
    (hk:0<k) (hl:0<l) (hbig:q^K+1<k*p^E) (c:ℤ) (hc:c=1∨c= -1)
    (a b a' b':ℕ) (ha:a≤K) (hb:b≤K) (ha':a'≤K) (hb':b'≤K)
    (h1:(k:ℤ)*p^(E+a)-(l:ℤ)*q^(F+b)=c)
    (h2:(k:ℤ)*p^(E+a')-(l:ℤ)*q^(F+b')=c):
    a=a' := by
  have haux:∀ x y X Y:ℕ,x< X→X≤K→y≤K→Y≤K→
      (k:ℤ)*p^(E+x)-(l:ℤ)*q^(F+y)=c→(k:ℤ)*p^(E+X)-(l:ℤ)*q^(F+Y)=c→False:=by
    intro x y X Y hx hX hy hY h1 h2
    have hple:p^(E+x)<p^(E+X):=Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hqlt:y<Y:=by
      by_contra! h
      have hqle:q^(F+Y)≤q^(F+y):=Nat.pow_le_pow_right hq.pos (by omega)
      have hpl:(p:ℤ)^(E+x)<(p:ℤ)^(E+X):=by exact_mod_cast hple
      have hql:(q:ℤ)^(F+Y)≤(q:ℤ)^(F+y):=by exact_mod_cast hqle
      have hk':(0:ℤ)<k:=by exact_mod_cast hk
      have hl':(0:ℤ)<l:=by exact_mod_cast hl
      nlinarith only [h1,h2,mul_pos hk' (sub_pos.mpr hpl),mul_nonneg hl'.le (sub_nonneg.mpr hql)]
    have hbig':q^K+1<k*p^(E+x):=hbig.trans_le (Nat.mul_le_mul_left k (Nat.pow_le_pow_right hp.pos (by omega)))
    apply power_contact_spacing p q k l (E+x) (F+y) (X-x) (Y-y) K hp hq hpq hk hl (by omega) (by omega) (by omega) hbig' c hc h1
    rw [show E+x+(X-x)=E+X by omega,show F+y+(Y-y)=F+Y by omega]
    exact h2
  rcases lt_trichotomy a a' with h|h|h
  · exact False.elim (haux a b a' b' h ha' hb hb' h1 h2)
  · exact h
  · exact False.elim (haux a' b' a b h ha hb' hb h2 h1)

#print axioms power_contact_block_unique
end Erdos287.FreeLayerLift
