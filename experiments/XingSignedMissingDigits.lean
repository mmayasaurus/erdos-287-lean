import XingSignedRowZero
open scoped BigOperators
namespace Erdos287
/-- If a signed row denominator contains e+k digits of p, and the reduced
denominator has fewer than e, the numerator must contain k+1 digits. -/
theorem xing_signed_fraction_missing_digits (N:ℤ) (D p e k:ℕ)
    (hp:p.Prime) (hD:0<D) (hpD:p^(e+k)∣D)
    (hz:¬p^e∣((N:ℚ)/D).den) : (p:ℤ)^(k+1)∣N := by
  by_cases hN:N=0
  · simp [hN]
  let z:ℚ:=(N:ℚ)/D
  have hZ:z=(z.num:ℚ)/z.den:=(Rat.num_div_den z).symm
  have heq:N*(z.den:ℤ)=z.num*(D:ℤ):=by
    have hh:(N:ℚ)/(D:ℚ)=(z.num:ℚ)/(z.den:ℚ):=hZ
    exact_mod_cast (div_eq_div_iff (by positivity : (D:ℚ)≠0) (by positivity : (z.den:ℚ)≠0)).mp hh
  have hd:(p:ℤ)^(e+k)∣N*(z.den:ℤ):=by
    rw [heq]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hpD : (p:ℤ)^(e+k)∣(D:ℤ)) _
  have hnat:p^(e+k)∣N.natAbs*z.den:=by
    have hh:=Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_mul,Int.natAbs_pow] using hh
  have hn:N.natAbs≠0:=by simpa using hN
  have hv: e+k≤(N.natAbs*z.den).factorization p:=
    (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hn z.den_nz)).mp hnat
  rw [Nat.factorization_mul hn z.den_nz] at hv
  change e+k≤N.natAbs.factorization p+z.den.factorization p at hv
  have hlt:z.den.factorization p<e:=by
    by_contra! h
    exact hz ((hp.pow_dvd_iff_le_factorization z.den_nz).mpr h)
  have hnp:p^(k+1)∣N.natAbs:=(hp.pow_dvd_iff_le_factorization hn).mpr (by omega)
  apply Int.natAbs_dvd_natAbs.mp
  simpa [Int.natAbs_pow] using hnp
#print axioms xing_signed_fraction_missing_digits
end Erdos287
