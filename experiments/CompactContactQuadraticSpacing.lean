import CompactSparsePowerContacts
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- Distinct solutions of a fixed signed contact equation, ordered by
their first exponent, have at least quadratic separation in carrier size. -/
theorem contact_quadratic_spacing (p q k l e f a b:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hpq:p≠q) (hk:0<k) (hl:0<l) (ha:0<a)
    (c:ℤ) (hc:c=1∨c= -1)
    (h1:(k:ℤ)*p^e-(l:ℤ)*q^f=c)
    (h2:(k:ℤ)*p^(e+a)-(l:ℤ)*q^(f+b)=c):
    (k*p^e)*(k*p^e)≤ k*p^(e+a) := by
  have hne:p^a≠q^b:=by
    intro he
    have hdiv:p∣p^a:=dvd_pow_self p (by omega)
    rw [he] at hdiv
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdiv))
  have hne':(p:ℤ)^a-(q:ℤ)^b≠0:=by
    intro h
    apply hne
    exact_mod_cast (sub_eq_zero.mp h)
  have hdiff:(k:ℤ)*p^e*((p:ℤ)^a-(q:ℤ)^b)=c*(1-(q:ℤ)^b):=by
    rw [pow_add,pow_add] at h2
    nlinarith only [h2,congrArg (fun x:ℤ=>x*(q:ℤ)^b) h1]
  have hdiff2:(l:ℤ)*q^f*((p:ℤ)^a-(q:ℤ)^b)=c*(1-(p:ℤ)^a):=by
    rw [pow_add,pow_add] at h2
    nlinarith only [h2,congrArg (fun x:ℤ=>x*(p:ℤ)^a) h1]
  have hdiff' : |(l:ℤ)*q^f| * |(p:ℤ)^a-(q:ℤ)^b| = |c| * |1-(p:ℤ)^a|:=by
    simpa only [abs_mul] using congrArg abs hdiff2
  have hc':|c|=1:=by rcases hc with rfl|rfl <;> decide
  have hone:1≤|(p:ℤ)^a-(q:ℤ)^b|:=by have hh:=abs_pos.mpr hne';omega
  have hpos:0≤(l:ℤ)*q^f:=by positivity
  have hp1:1≤(p:ℤ)^a:=by exact_mod_cast Nat.one_le_pow a p hp.pos
  rw [hc',one_mul,abs_of_nonneg hpos,abs_of_nonpos (by omega:1-(p:ℤ)^a≤0)] at hdiff'
  have hmul:=mul_le_mul_of_nonneg_left hone hpos
  have hpa:(k:ℤ)*p^e≤(p:ℤ)^a:=by
    rcases hc with rfl|rfl <;> nlinarith only [h1,hmul,hdiff']
  have hpa':k*p^e≤p^a:=by exact_mod_cast hpa
  rw [pow_add,Nat.mul_assoc]
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (k*p^e) hpa'
#print axioms contact_quadratic_spacing
end Erdos287.FreeLayerLift
