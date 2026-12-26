import WatchedResidualGrid
import GrowingMassMargin
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- Each watched full prime power is at most M, so the
remaining exact grid is still enormous. This rules out
a direct rounding argument using only those congruences. -/
theorem residual_grid_growth (P:Finset ℕ) (M:ℕ) (hM:7≤M)
    (hp:∀ p∈P,p.Prime) :
    let C:=∏ p∈P,p^Nat.log p M
    let D:=Nat.lcmUpto M/C
    2^M≤D*M^P.card := by
  classical
  let C:=∏ p∈P,p^Nat.log p M
  let D:=Nat.lcmUpto M/C
  have hc:C∣Nat.lcmUpto M:=by
    apply watched_prime_power_product_dvd P (fun p=>Nat.log p M) _ hp
    intro p hpP
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨pow_pos (hp p hpP).pos _,Nat.pow_log_le_self p (by omega)⟩)
  have he:D*C=Nat.lcmUpto M:=Nat.div_mul_cancel hc
  have hC:C≤M^P.card:=by
    calc
      _≤∏ _p∈P,M:=Finset.prod_le_prod' (fun p hpP=>Nat.pow_log_le_self p (by omega))
      _=_:=by simp
  calc
    _≤Nat.lcmUpto M:=Chebyshev.two_pow_le_lcmUpto hM
    _=D*C:=he.symm
    _≤_:=Nat.mul_le_mul_left D hC

/-- In sufficiently large logarithmic bands the residual
denominator after clearing the watched primes exceeds M.
Thus the small-grid sufficient condition cannot follow from
the watched congruence product alone. -/
theorem eventually_residual_grid_large :
    ∀ᶠ r:ℕ in atTop,∀ P:Finset ℕ,P.card=r→(∀ p∈P,p.Prime)→
      ∀ M:ℕ,2^(4*r)≤M→M<2^(4*(r+1))→
      M<Nat.lcmUpto M/(∏ p∈P,p^Nat.log p M) := by
  filter_upwards [eventually_poly_le_pow_two 2 20,eventually_ge_atTop (1:ℕ)] with r hpoly hr
  intro P hPc hP M hM hMu
  have hM0:0<M:=(show 0<(2:ℕ)^(4*r) by positivity).trans_le hM
  have hM7:7≤M:=by
    have h:2^4≤(2:ℕ)^(4*r):=Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hgrowth:=residual_grid_growth P M hM7 hP
  dsimp only at hgrowth
  rw [hPc] at hgrowth
  by_contra! hD
  have h1:2^M≤M^(r+1):=by
    calc
      _≤(Nat.lcmUpto M/(∏ p∈P,p^Nat.log p M))*M^r:=hgrowth
      _≤M*M^r:=Nat.mul_le_mul_right _ hD
      _=_:=by rw [pow_succ,Nat.mul_comm]
  have h2:M^(r+1)<(2:ℕ)^(4*(r+1)*(r+1)):=by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left hMu (by omega)
  have h3:4*(r+1)*(r+1)≤M:=by
    have h:4*(r+1)*(r+1)≤20*r^2:=by nlinarith [Nat.mul_le_mul_left r hr]
    exact h.trans (hpoly.trans ((Nat.pow_le_pow_right (by decide) (by omega : r≤4*r)).trans hM))
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (show (0:ℕ)<2 by decide) h3).trans h1)) h2
#print axioms residual_grid_growth
#print axioms eventually_residual_grid_large
end Erdos287
