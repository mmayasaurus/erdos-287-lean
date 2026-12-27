import ActualBandDeficitRecursion
open Filter
open scoped Topology BigOperators
namespace Erdos287
/-- Eventual threshold 4n/log n, floored to an integer. -/
noncomputable def markerCutoff (n:ℕ):ℕ := ⌊4*(n:ℝ)/Real.log n⌋₊

theorem eventually_marker_conditions :
    ∃ N:ℕ,∀ n≥N,
      markerCutoff n≤n ∧ n<markerCutoff n*markerCutoff n ∧
      (∀ p∈markerPrimes n (markerCutoff n),
        Real.log (Nat.lcmUpto (n/p):ℝ)+Real.log ((n/p:ℕ):ℝ)<Real.log (p:ℝ)) := by
  obtain ⟨N,hN⟩:=eventually_marker_grid_small
  have hlog:Tendsto (fun n:ℕ=>Real.log (n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs:∀ᶠ x:ℝ in atTop, Real.log x≤Real.sqrt x:=by
    have hh:=(isLittleO_log_rpow_atTop (by norm_num:(0:ℝ)<1/2)).bound (by norm_num:(0:ℝ)<1)
    filter_upwards [hh,eventually_gt_atTop (1:ℝ)] with x hx hx1
    rw [one_mul,Real.norm_of_nonneg (Real.log_nonneg hx1.le),Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),←Real.sqrt_eq_rpow] at hx
    exact hx
  have hnat:=tendsto_natCast_atTop_atTop.eventually hs
  have hlarge:∀ᶠ n:ℕ in atTop,4≤Real.log (n:ℝ) ∧ Real.log (n:ℝ)≤Real.sqrt n ∧ 2≤n ∧ N≤n:=by
    filter_upwards [hlog.eventually_ge_atTop 4,hnat,eventually_ge_atTop (2:ℕ),eventually_ge_atTop N] with n h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  rw [eventually_atTop] at hlarge
  obtain ⟨B,hB⟩:=hlarge
  refine ⟨B,?_⟩
  intro n hn
  obtain ⟨hl,hs,hn2,hnN⟩:=hB n hn
  have hl0:0<Real.log (n:ℝ):=by linarith
  have hnR:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  let y:=4*(n:ℝ)/Real.log n
  have hy0:0≤y:=by positivity
  have hyY:(markerCutoff n:ℝ)≤y:=Nat.floor_le hy0
  have hYy:y<(markerCutoff n:ℝ)+1:=Nat.lt_floor_add_one _
  have hY:n≥markerCutoff n:=by
    have hyN:y≤n:=by dsimp [y];apply (div_le_iff₀ hl0).2;nlinarith
    exact_mod_cast hyY.trans hyN
  have hs0:1≤Real.sqrt (n:ℝ):=by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast (show 1≤n by omega)
  have hs2:Real.sqrt (n:ℝ)^2=n:=Real.sq_sqrt hnR.le
  have hsy:4*Real.sqrt (n:ℝ)≤y:=by
    dsimp [y];apply (le_div_iff₀ hl0).2
    nlinarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (n:ℝ))]
  have hYlarge:Real.sqrt (n:ℝ)<markerCutoff n:=by linarith
  have hYsq:n<markerCutoff n*markerCutoff n:=by
    exact_mod_cast (show (n:ℝ)<(markerCutoff n:ℝ)*(markerCutoff n:ℝ) from by nlinarith [sq_nonneg ((markerCutoff n:ℝ)-Real.sqrt (n:ℝ)), mul_pos (sub_pos.mpr hYlarge) (show 0<Real.sqrt (n:ℝ) by linarith)])
  refine ⟨hY,hYsq,?_⟩
  intro p hp
  obtain ⟨hmem,hpY⟩:=Finset.mem_filter.mp hp
  obtain ⟨hpn,hpr⟩:=Nat.mem_primesLE.mp hmem
  have hpR:(0:ℝ)<p:=by exact_mod_cast hpr.pos
  have hpY':(markerCutoff n:ℝ)+1≤p:=by exact_mod_cast (show markerCutoff n+1≤p by omega)
  have hyp:y<p:=hYy.trans_le hpY'
  have hpmark:4*(n:ℝ)<(p:ℝ)*Real.log n:=(div_lt_iff₀ hl0).mp hyp
  have hk:(0:ℕ)<n/p:=Nat.div_pos hpn hpr.pos
  have hkp:(n/p:ℕ)*p≤n:=Nat.div_mul_le_self _ _
  have hkpR:((n/p:ℕ):ℝ)*(p:ℝ)≤n:=by exact_mod_cast hkp
  have hklog:((n/p:ℕ):ℝ)≤Real.log n/4:=by
    apply (le_div_iff₀ (by norm_num:(0:ℝ)<4)).2
    apply le_of_lt
    apply lt_of_mul_lt_mul_right ?_ hpR.le
    nlinarith
  exact hN n hnN p (n/p) hpr.pos hk hpmark hklog
#print axioms eventually_marker_conditions
end Erdos287

namespace Erdos287
/-- Integrated eventual exact full entropy recursion and lower
deficit recursion for actual terminal bands, with uniform core
entropy bound. All their analytic thresholds are supplied by Lean. -/
theorem eventual_actual_entropy_recursions (α:ℝ) (ha:0≤α) :
    ∃ N:ℕ,∀ n≥N,
      let Y:=markerCutoff n
      fullEntropy n=poolEntropy (smoothSites n Y)+
        ∑ p∈markerPrimes n Y,fullEntropy (n/p) ∧
      (∑ p∈markerPrimes n Y,bandDeficit α (n/p))≤bandDeficit α n ∧
      poolEntropy (smoothSites n Y)≤11*(n:ℝ)/Real.log n := by
  obtain ⟨B,hB⟩:=eventually_marker_conditions
  obtain ⟨C,hC⟩:=eventually_smooth_core_entropy
  refine ⟨max (max B C) 2,?_⟩
  intro n hn
  obtain ⟨hY,hYsq,hsmall⟩:=hB n (by omega)
  have hn2:2≤n:=by omega
  have hh:0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hfloor:(markerCutoff n:ℝ)≤4*(n:ℝ)/Real.log n:=Nat.floor_le (by positivity)
  exact ⟨actual_full_entropy_recursion n _ hYsq hsmall,
    actual_band_entropy_deficit_recursion α n _ ha hYsq hsmall,
    hC n (by omega) _ hY hfloor⟩
#print axioms eventual_actual_entropy_recursions
end Erdos287
