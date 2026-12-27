import MarkerLogBound
import PolylogSeparationBudget
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- For all sufficiently large parent heights n, any marker above
4n/log n has cofactor grid small enough to force exact factorization.
No uniform PNT for growing intervals is assumed. -/
theorem eventually_marker_grid_small :
    ∃ N:ℕ,∀ n≥N,∀ p k:ℕ,0<p→0<k→
      4*(n:ℝ)<(p:ℝ)*Real.log n→(k:ℝ)≤Real.log n/4→
      Real.log (Nat.lcmUpto k:ℝ)+Real.log (k:ℝ)<Real.log (p:ℝ) := by
  obtain ⟨B,hB⟩:=eventually_lcm_log_two
  have hlog:Tendsto (fun n:ℕ=>Real.log (n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall:=hlog.eventually (eventually_log_power_small 4 1)
  have hlarge:=hlog.eventually (eventually_ge_atTop (4*(B:ℝ)+4))
  have hall:∀ᶠ n:ℕ in atTop,
      4*Real.log (Real.log (n:ℝ))<Real.log n/2 ∧
      4*(B:ℝ)+4≤Real.log n ∧ 1<n := by
    filter_upwards [hsmall,hlarge,eventually_gt_atTop (1:ℕ)] with n hn hb hn1
    exact ⟨by simpa using hn,hb,hn1⟩
  rw [eventually_atTop] at hall
  obtain ⟨N,hN⟩:=hall
  refine ⟨N,?_⟩
  intro n hn p k hp hk hmark hcof
  obtain ⟨hs,hBlarge,hn1⟩:=hN n hn
  have hlogn:0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast hn1)
  have hpR:(0:ℝ)<p:=by exact_mod_cast hp
  have hkR:(0:ℝ)<k:=by exact_mod_cast hk
  have hkn:Real.log (k:ℝ)≤Real.log (Real.log (n:ℝ)):=
    Real.log_le_log hkR (by linarith)
  let j:=max B k
  have hj: B≤j:=le_max_left _ _
  have hjk:k≤j:=le_max_right _ _
  have hjR:(j:ℝ)≤Real.log n/4:=by
    dsimp [j]
    rw [Nat.cast_max]
    exact max_le (by linarith) hcof
  have hdiv:Nat.lcmUpto k∣Nat.lcmUpto j:=by
    apply Finset.lcm_dvd
    intro d hd
    exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1,
      (Finset.mem_Icc.mp hd).2.trans hjk⟩)
  have hlogD:Real.log (Nat.lcmUpto k:ℝ)≤2*(j:ℝ):=
    (Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos k)
      (by exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos j) hdiv)).trans (hB j hj)
  have hprod:(n:ℝ)<(p:ℝ)*Real.log n:=by
    nlinarith [show (0:ℝ)<n by positivity]
  have hlogs:=Real.log_lt_log (show (0:ℝ)<n by positivity) hprod
  rw [Real.log_mul hpR.ne' hlogn.ne'] at hlogs
  linarith
#print axioms eventually_marker_grid_small
end Erdos287
