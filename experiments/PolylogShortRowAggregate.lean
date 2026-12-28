import ActualShortPrimeRows
import EventuallyDyadicBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter
open scoped Topology BigOperators
namespace Erdos287
/-- A polynomial in the logarithmic scale can be bounded by
2^k with k an arbitrarily small fixed proportion of n. -/
theorem eventual_polylog_below_dyadic_fraction (C t D:ℕ) (hD:0<D):
    ∀ᶠ n:ℕ in atTop,C*n^t≤2^(n/D) := by
  obtain ⟨N,hN⟩:=eventually_atTop.mp (eventually_poly_le_dyadic ((C:ℝ)*D^t) t (by positivity))
  filter_upwards [eventually_ge_atTop (D*N)] with n hn
  have hdiv:N≤n/D:=(Nat.le_div_iff_mul_le hD).2 (by simpa [mul_comm] using hn)
  have h:=hN (n/D) hdiv
  have hlt:n≤D*(n/D+1):=by
    have he:=Nat.div_add_mod n D
    have hm:=Nat.mod_lt n hD
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hh:=Nat.pow_le_pow_left hlt t
  have hhr:(n:ℝ)^t≤((D:ℝ)*((n/D:ℕ)+1))^t:=by exact_mod_cast hh
  rw [mul_pow] at hhr
  exact_mod_cast (show (C:ℝ)*(n:ℝ)^t≤(2:ℝ)^(n/D) from (mul_le_mul_of_nonneg_left hhr (by positivity)).trans (by simpa [mul_assoc] using h))
/-- All ordinary prime rows whose cofactor heights are below a
fixed polynomial in log M have negligible total support. -/
theorem eventual_polylog_short_prime_budget (R C t:ℕ) (hR:0<R):
    ∀ᶠ n:ℕ in atTop,∀ (P:Finset ℕ) (M:ℕ),
    0<M→n=Nat.log 2 M→
    (∀ p∈P,p.Prime∧p≤M∧M/p<C*n^t)→
    (R:ℝ)*(∑ p∈P,((M/p:ℕ):ℝ))≤M := by
  let D:=96*R+4
  have hD:0<D:=by dsimp [D];omega
  obtain ⟨L0,hL0⟩:=eventually_actual_short_prime_rows
  filter_upwards [eventual_polylog_below_dyadic_fraction C t D hD,eventually_ge_atTop (max D (2*L0+2))] with n hp hn
  intro P M hM hlog hP
  let k:=n/D
  have hDle:D≤n:=(le_max_left _ _).trans hn
  have hk:1≤k:=(Nat.le_div_iff_mul_le hD).2 (by simpa using hDle)
  have hkn:k≤n:=Nat.div_le_self _ _
  have hprod:k*D≤n:=Nat.div_mul_le_self _ _
  have hD2:2≤D:=by dsimp [D];omega
  have hkn2:2*k≤n:=by nlinarith
  have hL:L0≤n-k:=by have h:2*L0+2≤n:=(le_max_right _ _).trans hn;omega
  have hsum:=hL0 P M (C*n^t) k n hlog hM hkn hL hp hP
  have hratio:(48*R+2)*k≤n:=by dsimp [D] at hprod;nlinarith
  have hlast:=dyadic_short_tolerance M n k R hR hk hratio hkn
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hlast
#print axioms eventual_polylog_below_dyadic_fraction
#print axioms eventual_polylog_short_prime_budget
end Erdos287
