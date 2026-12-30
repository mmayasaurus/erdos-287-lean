import CompactOneCofactorSpacing
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- If exponent jumps exceed the allowed cofactor size, neither cofactor
needs to be fixed. Two contacts force a multiplicative separation. -/
theorem all_cofactor_spacing (p q k k' l l' e f e' f' X Y K:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hk:0<k) (hk':0<k')
    (hK:k≤K) (hK':k'≤K) (hY:2*K*Y<X*X)
    (he:X≤p^e) (hu:p^e'≤Y) (hf:X≤q^f) (hf':X≤q^f')
    (ha:e<e') (hj:K<p^(e'-e)) (c c':ℤ) (hc:c=1∨c= -1) (hc':c'=1∨c'= -1)
    (h1:(k:ℤ)*p^e-(l:ℤ)*q^f=c)
    (h2:(k':ℤ)*p^e'-(l':ℤ)*q^f'=c'):False := by
  let a:=e'-e
  let v:=min f f'
  have hV:X≤q^v:=by
    dsimp [v];rcases le_total f f' with h|h
    · simpa [min_eq_left h] using hf
    · simpa [min_eq_right h] using hf'
  have hF:(q:ℤ)^v∣(q:ℤ)^f:=pow_dvd_pow _ (min_le_left _ _)
  have hF':(q:ℤ)^v∣(q:ℤ)^f':=pow_dvd_pow _ (min_le_right _ _)
  obtain ⟨r,hr⟩:=hF
  obtain ⟨s,hs⟩:=hF'
  have heq:e'=e+a:=by dsimp [a];omega
  rw [heq,pow_add,hs] at h2
  rw [hr] at h1
  have hd:c*(k':ℤ)*(p:ℤ)^a-c'*(k:ℤ)=(q:ℤ)^v*((k:ℤ)*(l':ℤ)*s-(k':ℤ)*(l:ℤ)*r*(p:ℤ)^a):=by
    nlinarith only [congrArg (fun x:ℤ=>x*(k:ℤ)) h2,congrArg (fun x:ℤ=>x*(k':ℤ)*(p:ℤ)^a) h1]
  have hk0:(0:ℤ)<k:=by exact_mod_cast hk
  have hk0':(1:ℤ)≤k':=by exact_mod_cast hk'
  have hka:(k:ℤ)≤K:=by exact_mod_cast hK
  have hkb:(k':ℤ)≤K:=by exact_mod_cast hK'
  have hj':(K:ℤ)<(p:ℤ)^a:=by exact_mod_cast hj
  have hpa:0<(p:ℤ)^a:=by exact_mod_cast (pow_pos hp.pos a)
  have hqv:0<(q:ℤ)^v:=by exact_mod_cast (pow_pos hq.pos v)
  have hdiff:(k:ℤ)<(k':ℤ)*(p:ℤ)^a:=by nlinarith only [hka,hj',mul_nonneg (show 0≤(k':ℤ)-1 by omega) hpa.le]
  have hpos:0 < |c*(k':ℤ)*(p:ℤ)^a-c'*(k:ℤ)| := by
    rcases hc with rfl|rfl <;> rcases hc' with rfl|rfl <;> apply abs_pos.mpr <;> nlinarith
  have hbound:|c*(k':ℤ)*(p:ℤ)^a-c'*(k:ℤ)|≤(K:ℤ)*((p:ℤ)^a+1):=by
    calc
      _≤|c*(k':ℤ)*(p:ℤ)^a|+|c'*(k:ℤ)|:=abs_sub _ _
      _=(k':ℤ)*(p:ℤ)^a+k:=by
        have hc1:|c|=1:=by rcases hc with rfl|rfl <;> decide
        have hc2:|c'|=1:=by rcases hc' with rfl|rfl <;> decide
        simp only [abs_mul,hc1,hc2,one_mul,abs_of_nonneg (show (0:ℤ)≤k' by omega),abs_of_nonneg hpa.le,abs_of_nonneg hk0.le]
      _≤_:=by nlinarith only [mul_nonneg (show 0≤(K:ℤ)-k' by omega) hpa.le,hka]
  have hdiv:(q:ℤ)^v∣|c*(k':ℤ)*(p:ℤ)^a-c'*(k:ℤ)| := by rw [hd,abs_mul,abs_of_nonneg hqv.le];exact dvd_mul_right _ _
  have hle:=Int.le_of_dvd hpos hdiv
  have hle':q^v≤K*(p^a+1):=by exact_mod_cast hle.trans hbound
  have hm:X*X≤2*K*Y:=by
    calc
      _≤p^e*(K*(p^a+1)):=Nat.mul_le_mul he (hV.trans hle')
      _≤p^e*(2*K*p^a):=by
        apply Nat.mul_le_mul_left
        have hh:1≤p^a:=Nat.one_le_pow _ _ hp.pos
        nlinarith
      _=2*K*p^e':=by rw [heq,pow_add];ring
      _≤2*K*Y:=Nat.mul_le_mul_left _ hu
  omega
#print axioms all_cofactor_spacing
end Erdos287.FreeLayerLift
