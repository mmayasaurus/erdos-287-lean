import XingSignedPartnerGrid
open scoped BigOperators
namespace Erdos287
/-- A short signed row must have exactly zero reciprocal mass if
the full correction lies on a grid missing its prime-power digit.
Unlike the positive-row obstruction, cancellations within the row
are allowed, but they must be exact. -/
theorem xing_signed_row_zero (x:ℚ) (N:ℤ) (D K p e:ℕ)
    (hp:p.Prime) (hD:0<D) (hpD:p^e∣D)
    (hsmall:-(p:ℤ)<N∧N<(p:ℤ))
    (hx:¬p^e∣x.den) (hK:¬p^e∣K)
    (hgrid:(x+(N:ℚ)/D).den∣K): N=0 := by
  let z:ℚ:=(N:ℚ)/D
  have hnot:¬p^e∣z.den:=by
    intro hz
    have h:=Rat.sub_den_dvd_lcm (x+z) x
    have he:x+z-x=z:=by ring
    rw [he] at h
    have hv:e≤(Nat.lcm (x+z).den x.den).factorization p:=
      (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (x+z).den_nz x.den_nz)).mp (hz.trans h)
    rw [Nat.factorization_lcm (x+z).den_nz x.den_nz] at hv
    change e≤max ((x+z).den.factorization p) (x.den.factorization p) at hv
    rcases le_max_iff.mp hv with h|h
    · exact hK (((hp.pow_dvd_iff_le_factorization (x+z).den_nz).mpr h).trans hgrid)
    · exact hx ((hp.pow_dvd_iff_le_factorization x.den_nz).mpr h)
  have hd:(p:ℤ)∣N:=by
    by_contra hN
    exact hnot (xing_signed_fraction_power N D p e hp hD hpD hN)
  obtain ⟨k,hk⟩:=hd
  have hp0:(0:ℤ)<p:=by exact_mod_cast hp.pos
  by_contra hne
  have hk0:k≠0:=fun h=>hne (by simp [hk,h])
  rcases lt_or_gt_of_ne hk0 with h|h
  · have h1:k≤ -1:=by omega
    have hm:=mul_le_mul_of_nonneg_left h1 hp0.le
    nlinarith [hsmall.1]
  · have h1:1≤k:=by omega
    have hm:=mul_le_mul_of_nonneg_left h1 hp0.le
    nlinarith [hsmall.2]
#print axioms xing_signed_row_zero
end Erdos287
