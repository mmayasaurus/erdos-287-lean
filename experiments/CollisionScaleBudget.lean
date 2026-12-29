import QuotientCollisionAverage
import VariableTagScale
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 400000
/-- The incidence average depends on current layer Q rather than
on the square of the number of previously allocated sites. If the
total reserve is at most Q times a polynomial, it can be handled
at every separated power scale. -/
theorem eventual_collision_scale_budget (d e f g A u B b D:ℕ) (he:0<e) (hfg:f<g):
    ∀ᶠ r:ℕ in atTop,∀ M Q W:ℕ,∀ S:Finset ℕ,
      0<W→W≤(A*r)^u→2^(4*e*r)≤Q→Q≤2^(4*f*r)→
      2^(4*g*r)≤M→M≤2^(4*d*r)→
      (∀ x∈S,0<x∧x≤M)→S.card≤Q*B*(A*r)^b→
      (∀ x∈S,x.divisors.card≤2^r)∧
      32000*2^r*S.card*2^r≤Q*2^(3*r)∧
      40*D*2^(3*r)≤M/(Q*W)∧
      10000000*(W+1)≤Nat.sqrt (Q/2^r) := by
  filter_upwards [eventual_divisor_card_exponential d,
    eventual_scaled_poly A b (32000*B),
    eventual_scaled_poly A u (40*D),eventual_scaled_poly A u 20000000,
    eventually_ge_atTop (1:ℕ)] with r hdiv hbudget hwidth hsize hr
  intro M Q W S hW hWn hQlo hQhi hMlo hMhi hS hcard
  have hr0:0<r:=by omega
  have hQ:0<Q:=(pow_pos (by decide:0<2) _).trans_le hQlo
  have hB:32000*B*(A*r)^b≤2^r:=hbudget
  have h1:32000*2^r*S.card*2^r≤Q*2^(3*r):=by
    calc
      _≤32000*2^r*(Q*B*(A*r)^b)*2^r:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard)
      _=Q*((32000*B*(A*r)^b)*2^r*2^r):=by ring
      _≤Q*(2^r*2^r*2^r):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hB))
      _=_:=by rw [←pow_add,←pow_add];congr 2;omega
  have hwidth':40*D*W≤2^r:=(Nat.mul_le_mul_left _ hWn).trans hwidth
  have h2:40*D*2^(3*r)≤M/(Q*W):=by
    apply (Nat.le_div_iff_mul_le (mul_pos hQ hW)).mpr
    calc
      _=Q*((40*D*W)*2^(3*r)):=by ring
      _≤2^(4*f*r)*(2^r*2^(3*r)):=Nat.mul_le_mul hQhi (Nat.mul_le_mul_right _ hwidth')
      _=2^(4*f*r+(r+3*r)):=by rw [←pow_add 2 r (3*r),←pow_add 2 (4*f*r) (r+3*r)]
      _≤2^(4*g*r):=Nat.pow_le_pow_right (by decide) (by nlinarith only [hfg])
      _≤M:=hMlo
  have hroot:2^r≤(Q/2^r).sqrt:=by
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le (pow_pos (by decide:0<2) _)).mpr
    rw [←pow_mul,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by nlinarith only [he,hr0])).trans hQlo
  have h3:10000000*(W+1)≤(Q/2^r).sqrt:=by
    have hh:10000000*(W+1)≤20000000*W:=by omega
    exact hh.trans ((Nat.mul_le_mul_left _ hWn).trans (hsize.trans hroot))
  exact ⟨fun x hx=>hdiv x (hS x hx).1 ((hS x hx).2.trans hMhi),h1,h2,h3⟩
#print axioms eventual_collision_scale_budget
end Erdos287
