import InverseEntropyThreshold
import PrimeCountingQuadratic
open Filter
open scoped Topology
namespace Erdos287

/-- Quantitative log form of the additive improvement in inverse
entropy height. Every increase in the information threshold
requires a calculable number of additional denominator sites. -/
theorem inverse_entropy_additive_log (X Y:ℕ) (hX:1<X) (hXY:X≤Y) :
    Real.log (Y:ℝ)-Real.log (X:ℝ) <
      (((inverseEntropy Y-inverseEntropy X:ℕ):ℝ)+1)*Real.log 2 := by
  obtain ⟨hm,h⟩:=inverse_entropy_growth X Y hX hXY
  have hY:0<Y:=by omega
  have hR:(Y:ℝ)<(2:ℝ)^(inverseEntropy Y-inverseEntropy X+1)*(X:ℝ):=by exact_mod_cast h
  have hlog:=Real.log_lt_log (by exact_mod_cast hY) hR
  rw [Real.log_mul (by positivity) (by exact_mod_cast (show X≠0 by omega)),Real.log_pow,Nat.cast_add,Nat.cast_one] at hlog
  linarith

/-- A useful elementary polynomial upper bound on inverse entropy.
For threshold X, logarithmic height r suffices once r is large
enough that there are r primes by height r². -/
theorem inverse_entropy_polylog_bound :
    ∃ R:ℕ,∀ r≥R,∀ X:ℕ,X≤2^r→inverseEntropy X≤r^2 := by
  have he:=eventually_prime_count_quadratic
  rw [eventually_atTop] at he
  obtain ⟨R,hR⟩:=he
  refine ⟨R,?_⟩
  intro r hr X hX
  have hπ:=hR r hr
  have hh:2^r≤entropyCount (r^2):=
    (Nat.pow_le_pow_right (by decide) hπ).trans (entropy_count_prime_lower _)
  by_contra! h
  have hm:=inverse_entropy_min X (r^2) h
  omega

/-- The inverse entropy threshold can be chosen at a base-P
power without any limiting regular variation statement. -/
theorem inverse_entropy_power_overshoot (P k l:ℕ) (hP:1<P) (hk:0<k) (hl:0<l) :
    ∃ Q:ℕ, P^k≤(entropyCount Q)^l ∧
      (entropyCount Q)^l<2^l*P^k ∧
      ∀ h<Q,(entropyCount h)^l<P^k := by
  classical
  have hex:∃ h:ℕ,P^k≤(entropyCount h)^l:=by
    refine ⟨inverseEntropy (P^k),?_⟩
    have hs:=inverse_entropy_spec (P^k)
    have hp:1≤entropyCount (inverseEntropy (P^k)):=entropy_count_pos _
    have hh:(entropyCount (inverseEntropy (P^k)))^1≤(entropyCount (inverseEntropy (P^k)))^l:=
      Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hs.trans (by simpa using hh)
  let Q:=Nat.find hex
  have hQ:P^k≤(entropyCount Q)^l:=Nat.find_spec hex
  have hmin:∀ h<Q,(entropyCount h)^l<P^k:=fun h hh=>lt_of_not_ge (Nat.find_min hex hh)
  have hQ0:0<Q:=by
    by_contra! hh
    have hz:Q=0:=by omega
    rw [hz,entropy_count_zero,one_pow] at hQ
    have hbig:1<P^k:=one_lt_pow₀ (by omega) hk.ne'
    omega
  let j:=Q-1
  have hj:j+1=Q:=by dsimp [j];omega
  have hjQ:j<Q:=by omega
  have hjsmall:=hmin j hjQ
  have hstep:entropyCount Q≤2*entropyCount j:=by rw [←hj]; exact entropy_count_succ_le j
  have hpow: (entropyCount Q)^l≤(2*entropyCount j)^l:=Nat.pow_le_pow_left hstep _
  rw [mul_pow] at hpow
  exact ⟨Q,hQ,hpow.trans_lt (Nat.mul_lt_mul_of_pos_left hjsmall (by positivity)),hmin⟩
#print axioms inverse_entropy_additive_log
#print axioms inverse_entropy_polylog_bound
#print axioms inverse_entropy_power_overshoot
end Erdos287
