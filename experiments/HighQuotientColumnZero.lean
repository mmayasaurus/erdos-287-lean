import ThresholdLCMDivisor
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- A high row's cleared reciprocal weights at a fixed valuation
are common scalar multiples of the inverse column primes, in the
full high quotient modulus (not just the prime digit). -/
theorem high_quotient_column_scalar (M B p j s q:ℕ)
    (hp:p.Prime) (hj:j≤Nat.log p M) (hB:B≤M)
    (hs:0<s) (hq:0<q) (hcop:q.Coprime p)
    (hco:s.Coprime p) (hsite:p^j*(s*q)≤M):
    let h:=Nat.log p M-Nat.log p B
    let u:=((Nat.lcmUpto M/p^Nat.log p M:ℕ):ZMod (p^h))*
      ((s:ZMod (p^h))⁻¹)*(p^(Nat.log p M-j):ZMod (p^h))
    ((Nat.lcmUpto M/(p^j*(s*q)):ℕ):ZMod (p^h))=u*(q:ZMod (p^h))⁻¹ := by
  dsimp only
  let Q:=p^(Nat.log p M-Nat.log p B)
  let D:=Nat.lcmUpto M
  let e:=Nat.log p M
  let f:=D/(p^j*(s*q))/p^(e-j)
  have hD:p^e∣D:=(hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero M)).mpr (by dsimp [D,e];rw [Nat.factorization_lcmUpto M hp])
  have hnd:p^j*(s*q)∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos hs hq),hsite⟩)
  have hcop':(s*q).Coprime p:=hco.mul_left hcop
  have hw:= (protected_lcm_normalized_digit M p j (s*q) hp (Nat.mul_pos hs hq) hcop' hsite hj).1
  have hmul:f*(s*q)=D/p^e:=by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos e)
    have hpow:p^e=p^(e-j)*p^j:=by rw [←pow_add]; congr; omega
    calc
      _=(f*p^(e-j))*(p^j*(s*q)):=by rw [hpow];ring
      _=D:=by dsimp [f,D,e];rw [Nat.div_mul_cancel hw,Nat.div_mul_cancel hnd]
      _=_:=(Nat.div_mul_cancel hD).symm
  have hsU:(s:ZMod Q)*(s:ZMod Q)⁻¹=1:=ZMod.coe_mul_inv_eq_one _ (hco.pow_right _)
  have hqU:(q:ZMod Q)*(q:ZMod Q)⁻¹=1:=ZMod.coe_mul_inv_eq_one _ (hcop.pow_right _)
  have hcast:(f:ZMod Q)*((s:ZMod Q)*(q:ZMod Q))=(D/p^e:ℕ):=by
    rw [←Nat.cast_mul,←Nat.cast_mul,hmul]
  have hf:(f:ZMod Q)=((D/p^e:ℕ):ZMod Q)*(s:ZMod Q)⁻¹*(q:ZMod Q)⁻¹:=by
    calc
      _=(f:ZMod Q)*((s:ZMod Q)*(s:ZMod Q)⁻¹)*((q:ZMod Q)*(q:ZMod Q)⁻¹):=by rw [hsU,hqU,mul_one,mul_one]
      _=((f:ZMod Q)*((s:ZMod Q)*(q:ZMod Q)))*(s:ZMod Q)⁻¹*(q:ZMod Q)⁻¹:=by ring
      _=_:=by rw [hcast]
  have hweight:D/(p^j*(s*q))=f*p^(e-j):=(Nat.div_mul_cancel hw).symm
  change ((D/(p^j*(s*q)):ℕ):ZMod Q)=
    ((D/p^e:ℕ):ZMod Q)*(s:ZMod Q)⁻¹*(p^(e-j):ZMod Q)*(q:ZMod Q)⁻¹
  rw [hweight,Nat.cast_mul,hf,Nat.cast_pow]
  ring
#print axioms high_quotient_column_scalar
end Erdos287
