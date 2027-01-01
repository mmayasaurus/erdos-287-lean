import XingExchangeSignedPartners
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- If the numerator of a signed fraction is not divisible by p,
all powers of p in its unreduced denominator survive. -/
theorem xing_signed_fraction_power (N:ℤ) (D p e:ℕ)
    (hp:p.Prime) (hD:0<D) (hpD:p^e∣D) (hN:¬(p:ℤ)∣N):
    p^e∣((N:ℚ)/D).den := by
  let z:ℚ:=(N:ℚ)/D
  have hz:z=(z.num:ℚ)/z.den:=(Rat.num_div_den z).symm
  have heq:N*(z.den:ℤ)=z.num*(D:ℤ):=by
    have hh:(N:ℚ)/(D:ℚ)=(z.num:ℚ)/(z.den:ℚ):=hz
    exact_mod_cast (div_eq_div_iff (by positivity : (D:ℚ)≠0) (by positivity : (z.den:ℚ)≠0)).mp hh
  have hd:(p:ℤ)^e∣N*(z.den:ℤ):=by
    rw [heq]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hpD : (p:ℤ)^e∣(D:ℤ)) _
  have hcop:p.Coprime N.natAbs:=hp.coprime_iff_not_dvd.mpr (fun h=>hN (Int.natCast_dvd.mpr h))
  have hnat:p^e∣N.natAbs*z.den:=by
    have hh:=Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_mul,Int.natAbs_pow] using hh
  exact (hcop.pow_left e).dvd_of_dvd_mul_left hnat

/-- For two carriers p^e*c and p^e*d, opposite signs require equal
cofactors modulo p; same signs require opposite cofactors modulo p.
The cofactor numerator condition follows without assuming either sign. -/
theorem xing_two_signed_cofactor_condition (p e c d:ℕ) (s t:Bool)
    (hp:p.Prime) (hc:0<c) (hd:0<d)
    (h:¬p^e∣((if s then (1:ℚ)/(p^e*c:ℕ) else -(1:ℚ)/(p^e*c:ℕ))+
      (if t then (1:ℚ)/(p^e*d:ℕ) else -(1:ℚ)/(p^e*d:ℕ))).den):
    (p:ℤ)∣(if s then (d:ℤ) else -(d:ℤ))+(if t then (c:ℤ) else -(c:ℤ)) := by
  let N:ℤ:=(if s then (d:ℤ) else -(d:ℤ))+(if t then (c:ℤ) else -(c:ℤ))
  let D:ℕ:=p^e*c*d
  have hD:0<D:=mul_pos (mul_pos (pow_pos hp.pos _) hc) hd
  have hpow:p^e∣D:=by dsimp [D];rw [Nat.mul_assoc];exact dvd_mul_right _ _
  have he:(if s then (1:ℚ)/(p^e*c:ℕ) else -(1:ℚ)/(p^e*c:ℕ))+
      (if t then (1:ℚ)/(p^e*d:ℕ) else -(1:ℚ)/(p^e*d:ℕ))=(N:ℚ)/D:=by
    have hpq:(0:ℚ)<p:=by exact_mod_cast hp.pos
    have hcq:(0:ℚ)<c:=by exact_mod_cast hc
    have hdq:(0:ℚ)<d:=by exact_mod_cast hd
    cases s <;> cases t <;> simp [N,D] <;> push_cast <;> field_simp <;> ring
  rw [he] at h
  by_contra hN
  exact h (xing_signed_fraction_power N D p e hp hD hpow hN)

#print axioms xing_signed_fraction_power
#print axioms xing_two_signed_cofactor_condition
end
end Erdos287
