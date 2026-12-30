import CompactTopTrimLift
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- Two distinct large solutions of a fixed signed power contact cannot
have both exponent increments bounded by a fixed K. This uses only
unique factorization and integer arithmetic, not a bound for S-unit equations. -/
theorem power_contact_spacing (p q k l e f a b K:ℕ) (hp:p.Prime) (hq:q.Prime) (hpq:p≠q)
    (hk:0<k) (hl:0<l) (hA:0<a) (ha:a≤K)
    (hb:b≤K) (hbig:q^K+1<k*p^e) (c:ℤ) (hc:c=1∨c= -1)
    (h1:(k:ℤ)*p^e-(l:ℤ)*q^f=c)
    (h2:(k:ℤ)*p^(e+a)-(l:ℤ)*q^(f+b)=c) : False := by
  have hne:p^a≠q^b:=by
    intro he
    have hdiv:p∣p^a:=dvd_pow_self p (by omega)
    rw [he] at hdiv
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdiv))
  have hne':(p:ℤ)^a-(q:ℤ)^b≠0:=by
    intro h
    apply hne
    exact_mod_cast (sub_eq_zero.mp h)
  have hlarge:((q:ℤ)^K)+1<(k:ℤ)*p^e:=by exact_mod_cast hbig
  have hbound:(q:ℤ)^b≤(q:ℤ)^K:=by exact_mod_cast (Nat.pow_le_pow_right hq.pos hb)
  have hq0:1≤(q:ℤ)^b:=by exact_mod_cast (Nat.one_le_pow b q hq.pos)
  have hdiff:(k:ℤ)*p^e*((p:ℤ)^a-(q:ℤ)^b)=c*(1-(q:ℤ)^b):=by
    rw [pow_add,pow_add] at h2
    nlinarith only [h2, congrArg (fun x:ℤ=>x*(q:ℤ)^b) h1]
  have hdiff' : |(k:ℤ)*p^e| * |(p:ℤ)^a-(q:ℤ)^b|=|c| * |1-(q:ℤ)^b|:=by
    simpa only [abs_mul] using congrArg abs hdiff
  have hc':|c|=1:=by rcases hc with rfl|rfl <;> decide
  have hone:1≤|(p:ℤ)^a-(q:ℤ)^b|:=by
    have hh:=abs_pos.mpr hne'
    omega
  have hpos:0≤(k:ℤ)*p^e:=by positivity
  rw [hc',one_mul,abs_of_nonneg hpos,abs_of_nonpos (by omega:1-(q:ℤ)^b≤0)] at hdiff'
  have hmul:=mul_le_mul_of_nonneg_left hone hpos
  nlinarith only [hmul,hdiff',hlarge,hbound]

#print axioms power_contact_spacing
end Erdos287.FreeLayerLift
