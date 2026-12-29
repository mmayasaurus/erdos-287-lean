import EqualIncrementIntegerPacking
import ProtectedMultiplierPower
namespace Erdos287

/-- When the common scale is built from a smooth multiplier times
the LCM of small integers, every endpoint inherits a bound on
its maximal prime power far below the denominator scale. -/
theorem equal_pair_smooth (N s B j : ℕ) (hs:0 < s) (hj:1  ≤  j) (hjN:j ≤ N)
    (hB:boundedPrimePowers s B) :
    let K := 2*s*Nat.lcmUpto (2*N+1)
    boundedPrimePowers (equalPair K j).1 (2*B*(2*N+1)*N) ∧
      boundedPrimePowers (equalPair K j).2 (2*B*(2*N+1)*N) := by
  let D:=Nat.lcmUpto (2*N+1)
  let K:=2*s*D
  have hD0:0 < D:=Nat.lcmUpto_pos _
  have hD : boundedPrimePowers D (2*N+1) := by
    intro p hp
    dsimp [D]
    rw [Nat.factorization_lcmUpto _ hp]
    exact Nat.pow_log_le_self p (by omega)
  have hdiv1 : 2*j+1∣D := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  have hdiv2 : j+1∣D := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  have hscale : boundedPrimePowers (2*s) (2*B) :=
    bounded_prime_powers_mul 2 s 2 B (by decide) hs.ne' (small_factor_power_bound 2 2 (by decide) le_rfl) hB
  have hscale0:0 < 2*s:=by omega
  have haux : ∀ d,0 < d→d∣D→boundedPrimePowers (K/d*j) (2*B*(2*N+1)*N) := by
    intro d hd hdd
    obtain ⟨v,hv⟩:=hdd
    have hv0:0 < v:=by
      by_contra! hh
      have hvz:v=0:=by omega
      rw [hv,hvz,mul_zero] at hD0
      omega
    have hvD:v∣D:=⟨d,by rw [hv,mul_comm]⟩
    have hvBound:boundedPrimePowers v (2*N+1) := by
      intro p hp
      have hle:=((Nat.factorization_le_iff_dvd hv0.ne' hD0.ne').2 hvD) p
      exact (Nat.pow_le_pow_right hp.pos hle).trans (hD p hp)
    have hmul : K=(2*s*v)*d := by dsimp [K]; rw [hv]; ring
    rw [hmul,Nat.mul_div_cancel _ hd]
    exact bounded_prime_powers_mul (2*s*v) j (2*B*(2*N+1)) N
      (Nat.mul_ne_zero hscale0.ne' hv0.ne') (by omega)
      (bounded_prime_powers_mul (2*s) v (2*B) (2*N+1) hscale0.ne' hv0.ne' hscale hvBound)
      (small_factor_power_bound j N (by omega) hjN)
  exact ⟨haux _ (by omega) hdiv1,haux _ (by omega) hdiv2⟩

#print axioms equal_pair_smooth
end Erdos287
