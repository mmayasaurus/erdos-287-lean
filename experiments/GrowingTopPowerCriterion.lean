import TopPowerLogCriterion
import InteriorGrowingMass
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- Both cofactor and exponent bounds are eventually polynomial
in log M, uniformly on the chosen scale bands. -/
theorem eventually_top_scale_bounds :
    ∀ᶠ r:ℕ in atTop,∀ M:ℕ,2^(4*r)≤M→
      (4*(r^2+2*r+1):ℝ)≤(Real.log (M:ℝ))^4 ∧
      (4*(r+1):ℝ)≤(Real.log (M:ℝ))^4 := by
  filter_upwards [eventually_ge_atTop (4:ℕ)] with r hr
  intro M hM
  have hM0:0<M:=(show 0<(2:ℕ)^(4*r) by positivity).trans_le hM
  have hlog: (r:ℝ)≤Real.log (M:ℝ):=by
    have h:=Real.log_le_log (show 0<(2:ℝ)^(4*r) by positivity) (show (2:ℝ)^(4*r)≤M by exact_mod_cast hM)
    rw [Real.log_pow] at h
    push_cast at h
    have h2: (1/2:ℝ)<Real.log 2:=Real.log_two_gt_d9.trans' (by norm_num)
    have hnon:0≤(r:ℝ):=by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2.le hnon]
  have hrR:4≤(r:ℝ):=by exact_mod_cast hr
  have h4:(r:ℝ)^4≤(Real.log (M:ℝ))^4:=pow_le_pow_left₀ (by positivity) hlog _
  have hs:4*((r:ℝ)^2+2*r+1)≤(r:ℝ)^4:=by
    have h1: 4*((r:ℝ)+1)≤(r:ℝ)^2+ (r:ℝ)^2:=by nlinarith
    have h2: 2*((r:ℝ)+1)≤(r:ℝ)^2:=by nlinarith
    have h3:=mul_le_mul_of_nonneg_right h2 (show 0≤2*((r:ℝ)+1) by positivity)
    have h4:=mul_le_mul_of_nonneg_left h2 (show 0≤(r:ℝ)^2 by positivity)
    nlinarith
  refine ⟨hs.trans h4,?_⟩
  calc
    4*((r:ℝ)+1)≤4*((r:ℝ)^2+2*r+1):=by nlinarith
    _≤(r:ℝ)^4:=hs
    _≤_:=h4

/-- The asymptotic criterion reduces all high-carrier adjacency
questions to the single four-base bound. -/
theorem eventually_growing_top_separated (hbound:∀ B E:ℝ,1≤B→1≤E→topPowerLogBound B E) :
    ∀ᶠ r:ℕ in atTop,∀ M:ℕ,2^(4*r)≤M→
      let B:=4*(r^2+2*r+1)
      let L:=4*(r+1)
      ∀ p q i j u v : ℕ, (0 < p) → (0 < q) → (p ≤ r^2) → (q ≤ r^2) →
        (1 ≤ i) → (i ≤ L) → (1 ≤ j) → (j ≤ L) → (0 < u) → (u ≤ B) → (0 < v) → (v ≤ B) →
        M≤B*q^j→u*p^i+1≠v*q^j := by
  have hlog: Tendsto (fun r:ℕ=>((r:ℝ))) atTop atTop:=tendsto_natCast_atTop_atTop
  obtain ⟨X,hX⟩:=eventually_atTop.mp eventually_polylog_separation_budget
  filter_upwards [eventually_top_scale_bounds,hlog.eventually_ge_atTop X,eventually_ge_atTop (4:ℕ)] with r hb hXr hr
  intro M hM B L p q i j u v hp hq hpB hqB hi hiL hj hjL hu huB hv hvB hscale
  have hM0:0<M:=(show 0<(2:ℕ)^(4*r) by positivity).trans_le hM
  have hrlog:(r:ℝ)≤Real.log (M:ℝ):=by
    have h:=Real.log_le_log (show 0<(2:ℝ)^(4*r) by positivity) (show (2:ℝ)^(4*r)≤M by exact_mod_cast hM)
    rw [Real.log_pow] at h
    push_cast at h
    have h2: (1/2:ℝ)<Real.log 2:=Real.log_two_gt_d9.trans' (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h2.le (show 0≤(r:ℝ) by positivity)]
  have hB:1≤B:=by dsimp [B];omega
  have hL:1≤L:=by dsimp [L];omega
  have hB':1≤(B:ℝ):=by exact_mod_cast hB
  have hL':1≤(L:ℝ):=by exact_mod_cast hL
  obtain ⟨hBR,hLR⟩:=hb M hM
  have hBR':(B:ℝ)≤(Real.log (M:ℝ))^4:=by simpa [B] using hBR
  have hLR':(L:ℝ)≤(Real.log (M:ℝ))^4:=by simpa [L] using hLR
  have hineq:=hX _ (hXr.trans hrlog) B L hB' hBR' hL' hLR'
  apply adjacent_top_power_log_criterion M B L u v p q i j hM0 hB hL hu hv hp hq huB hvB _ _ hiL hjL hscale hineq (hbound B L hB' hL')
  · dsimp [B];nlinarith
  · dsimp [B];nlinarith
#print axioms eventually_top_scale_bounds
#print axioms eventually_growing_top_separated
end Erdos287
