import RoughAmbientPoly
import RoughAmbientWidth
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 300000
/-- A tag of 2^r (far below the square-root scale when e is large)
satisfies the geometry and smooth-buffer inequalities at separated
intermediate scales. -/
theorem eventual_small_tag_geometry (d e A u:ℕ) (he:0<e) :
    let depth:=4*d+2
    ∀ᶠ r:ℕ in atTop,∀ M Q W:ℕ,
      0<W→W≤(A*r)^u→2^(4*e*r)≤Q→Q*W≤M→M≤2^(4*d*r)→
      100000*(W+1)≤Nat.sqrt (Q*W/2^r) ∧
      2^r≤Q*W/2^r ∧
      (5*W)^depth*(2^(depth*(4*depth*depth)+depth)*(M/(Q*W)))<(2^r)^depth ∧
      5*(Q*W/2^r)≤2^((4*d+4)*r) := by
  dsimp only
  let depth:=4*d+2
  filter_upwards [eventual_scaled_poly A u 200000,
    eventual_scaled_poly A (u*depth) (5^depth*2^(depth*(4*depth*depth)+depth)),
    eventually_ge_atTop (1:ℕ)] with r hpoly hsmall hr
  intro M Q W hW hWa hQ hQM hM
  have hr0:0<r:=by omega
  have hQW:2^(4*e*r)≤Q*W:=hQ.trans (by simpa using Nat.mul_le_mul_left Q (show 1≤W by omega))
  have hbig:2^(3*r)≤Q*W/2^r:=by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by nlinarith only [he,hr0])).trans hQW
  have hs:2^r≤Nat.sqrt (Q*W/2^r):=by
    apply Nat.le_sqrt'.mpr
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hbig
  have hsize:100000*(W+1)≤Nat.sqrt (Q*W/2^r):=by
    have h:100000*(W+1)≤200000*W:=by omega
    exact h.trans ((Nat.mul_le_mul_left _ hWa).trans (hpoly.trans hs))
  have hdt:2^r≤Q*W/2^r:=(Nat.pow_le_pow_right (by decide) (by omega)).trans hbig
  have hF:(5*W)^depth*2^(depth*(4*depth*depth)+depth)≤2^r:=by
    calc
      _≤(5*((A*r)^u))^depth*2^(depth*(4*depth*depth)+depth):=Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hWa) _)
      _=(5^depth*2^(depth*(4*depth*depth)+depth))*(A*r)^(u*depth):=by rw [mul_pow,←pow_mul];ring
      _≤_:=hsmall
  have hb:(5*W)^depth*(2^(depth*(4*depth*depth)+depth)*(M/(Q*W)))<(2^r)^depth:=by
    calc
      _=((5*W)^depth*2^(depth*(4*depth*depth)+depth))*(M/(Q*W)):=by ring
      _≤2^r*M:=Nat.mul_le_mul hF (Nat.div_le_self _ _)
      _≤2^r*2^(4*d*r):=Nat.mul_le_mul_left _ hM
      _=2^(r+4*d*r):=(pow_add 2 r (4*d*r)).symm
      _<2^(r*depth):=Nat.pow_lt_pow_right (by decide) (by dsimp [depth];nlinarith only [hr0])
      _=(2^r)^depth:=pow_mul 2 r depth
  have hT:5*(Q*W/2^r)≤2^((4*d+4)*r):=by
    calc
      _≤8*M:=Nat.mul_le_mul (by decide) ((Nat.div_le_self _ _).trans hQM)
      _≤8*2^(4*d*r):=Nat.mul_le_mul_left _ hM
      _=2^(3+4*d*r):=(pow_add 2 3 (4*d*r)).symm
      _≤_:=Nat.pow_le_pow_right (by decide) (by nlinarith only [hr0])
  exact ⟨hsize,hdt,hb,hT⟩

theorem eventual_wide_scale_pool (f g A u:ℕ) (hfg:f<g):
    ∀ᶠ r:ℕ in atTop,∀ M Q W:ℕ,
      0<Q*W→W≤(A*r)^u→Q≤2^(4*f*r)→2^(4*g*r)≤M→
      40*2^(2*r)≤M/(Q*W) := by
  filter_upwards [eventual_scaled_poly A u 1,eventually_ge_atTop (6:ℕ)] with r hpoly hr
  intro M Q W hQW hW hQ hM
  have hW':W≤2^r:=hW.trans (by simpa using hpoly)
  apply (Nat.le_div_iff_mul_le hQW).mpr
  calc
    _≤(2^r*2^(2*r))*(2^(4*f*r)*2^r):=Nat.mul_le_mul
      (Nat.mul_le_mul_right _ ((show 40≤2^6 by decide).trans (Nat.pow_le_pow_right (by decide) hr)))
      (Nat.mul_le_mul hQ hW')
    _=2^(4*f*r+4*r):=by rw [←pow_add,←pow_add,←pow_add];congr 1;ring
    _≤2^(4*g*r):=Nat.pow_le_pow_right (by decide) (by nlinarith only [hfg])
    _≤M:=hM
#print axioms eventual_small_tag_geometry
#print axioms eventual_wide_scale_pool
end Erdos287
