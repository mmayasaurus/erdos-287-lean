import ProtectedBudgetFromCutoff
import GrowingPrimeSmallCoreRate
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- On logarithmic scale bands the additional digit-reserve budget
is eventually automatic, using the same cutoff as the small-core theorem. -/
theorem eventually_growing_protected_budget :
    ∀ᶠ r:ℕ in atTop, ∀ M:ℕ,M<2^(4*(r+1)) →
      let A:=4*r^3
      let K:=max ((64*A*r)^2) (16*A*2^r)
      32*A*(2*r+2*(r*Nat.log 2 M)+1)≤K := by
  filter_upwards [eventually_poly_le_pow_two 2 40,eventually_gt_atTop (0:ℕ)] with r hpoly hr
  intro M hM
  dsimp only
  have hlog:Nat.log 2 M<4*(r+1):=by
    by_contra! h
    have hpos:0<M:=by
      by_contra! hh
      have he:M=0:=by omega
      rw [he,Nat.log_zero_right] at h
      omega
    exact (not_le_of_gt hM) ((Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_log_le_self 2 hpos.ne'))
  have hh:2*(2*r+2*(r*Nat.log 2 M)+1)≤40*r^2:=by
    have hl:Nat.log 2 M≤4*(r+1):=hlog.le
    have hmul:=Nat.mul_le_mul_left r hl
    nlinarith [Nat.mul_le_mul_left r (show 1≤r by omega), Nat.mul_self_le_mul_self (show 1≤r by omega)]
  apply le_trans _ (le_max_right _ _)
  calc
    _=16*(4*r^3)*(2*(2*r+2*(r*Nat.log 2 M)+1)):=by ring
    _≤16*(4*r^3)*(40*r^2):=Nat.mul_le_mul_left _ hh
    _≤_:=Nat.mul_le_mul_left _ hpoly
#print axioms eventually_growing_protected_budget
end Erdos287
