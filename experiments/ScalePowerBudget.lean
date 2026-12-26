import EventuallyDyadicBudget
import DivisorPowerBudget
open Filter
open scoped Topology
namespace Erdos287

/-- For any fixed exponent parameter t, the maximum divisor count
    over the range n≤3M² obeys an integer power bound once the
    dyadic height 2^k is large enough. -/
theorem dyadic_divisor_power (M B k t n:ℕ) (ht:0<t)
    (hM:M<2^(B+1)) (hB:B<t*(k+1)) (hn:0<n) (hnM:n≤3*M^2)
    (hconst:3*(48*t+1)^(48*t*2^(48*t))*2^(2*t)≤2^(2*t*k)) :
    n.divisors.card^12≤2^k := by
  have h := divisor_power_budget n (48*t) hn (by omega)
  have h1 : M≤2^(t*(k+1)) := hM.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : n≤3*(2^(t*(k+1)))^2 := hnM.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
  have h3 : n.divisors.card^(48*t)≤(2^k)^(4*t) := calc
    _≤(48*t+1)^(48*t*2^(48*t))*n := h
    _≤(48*t+1)^(48*t*2^(48*t))*(3*(2^(t*(k+1)))^2) :=
      Nat.mul_le_mul_left _ h2
    _=(3*(48*t+1)^(48*t*2^(48*t))*2^(2*t))*2^(2*t*k) := by
      rw [←pow_mul,show t*(k+1)*2=2*t*k+2*t by ring,pow_add]; ring
    _≤2^(2*t*k)*2^(2*t*k) := Nat.mul_le_mul_right _ hconst
    _=(2^k)^(4*t) := by rw [←pow_add,←pow_mul]; congr 1; ring
  have h4 : (n.divisors.card^12)^(4*t)≤(2^k)^(4*t) := by
    rw [←pow_mul,show 12*(4*t)=48*t by ring]
    exact h3
  exact (Nat.pow_le_pow_iff_left (by omega : 4*t≠0)).mp h4

/-- Given sufficiently large dyadic height compared with fixed
    tolerance Q, small twelfth powers imply all three Fourier
    budget inequalities. -/
theorem dyadic_thresholds (R E X Q:ℝ)
    (hR:0≤R) (hE:0≤E) (hX:1≤X) (hQ:0≤Q)
    (hr:R^12≤X) (he:E^12≤X)
    (h0:(2*Q)^12≤X^11) (h1:(28*Q)^12≤X^11)
    (h2:(128*Q^3)^4≤X^3) :
    2*E*Q≤X ∧ 28*R*Q≤X ∧ 128*R^2*E*Q^3≤X := by
  have hX0 : 0≤X := by linarith
  have hE0 : (2*E*Q)^12≤X^12 := calc
    _=(2*Q)^12*E^12 := by rw [←mul_pow]; congr 1; ring
    _≤X^11*X := mul_le_mul h0 he (by positivity) (by positivity)
    _=_ := by ring
  have hR0 : (28*R*Q)^12≤X^12 := calc
    _=(28*Q)^12*R^12 := by rw [←mul_pow]; congr 1; ring
    _≤X^11*X := mul_le_mul h1 hr (by positivity) (by positivity)
    _=_ := by ring
  have hprod : R^8*E^4≤X := by
    have h : (R^8*E^4)^3≤X^3 := calc
      _=R^12*R^12*E^12 := by ring
      _≤X*X*X := mul_le_mul (mul_le_mul hr hr (by positivity) hX0) he (by positivity) (by positivity)
      _=_ := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) hX0 (by decide)).mp h
  have hc : (128*R^2*E*Q^3)^4≤X^4 := calc
    _=(128*Q^3)^4*(R^8*E^4) := by ring
    _≤X^3*X := mul_le_mul h2 hprod (by positivity) (by positivity)
    _=_ := by ring
  exact ⟨(pow_le_pow_iff_left₀ (by positivity) hX0 (by decide)).mp hE0,
    (pow_le_pow_iff_left₀ (by positivity) hX0 (by decide)).mp hR0,
    (pow_le_pow_iff_left₀ (by positivity) hX0 (by decide)).mp hc⟩
#print axioms dyadic_divisor_power
#print axioms dyadic_thresholds
end Erdos287
