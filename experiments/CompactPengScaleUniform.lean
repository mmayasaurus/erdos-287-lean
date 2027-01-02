import Mathlib.Tactic
namespace Erdos287.CompactPole

/-- Relative logarithm growth can be charged against a fractional
power, uniformly throughout the half-line. -/
theorem compact_peng_log_growth (v v0:ℝ) (h0:0<v0) (hv:v0≤v) :
    Real.log (2+v) ≤ Real.log (2+v0)+1000*((v/v0)^(1/1000:ℝ)-1) := by
  let t:=v/v0
  have ht:1≤t:=(le_div_iff₀ h0).2 (by simpa using hv)
  have ht0:0<t:=by linarith
  have h2:0<2+v0:=by linarith
  have h3:0<2+v:=by linarith
  have he:2+v≤(2+v0)*t:=by
    have hT:v0*t=v:=by dsimp [t];field_simp
    nlinarith
  have hL:=Real.log_le_log h3 he
  rw [Real.log_mul h2.ne' ht0.ne'] at hL
  have htP:0<t^(1/1000:ℝ):=Real.rpow_pos_of_pos ht0 _
  have hP:=Real.log_le_sub_one_of_pos htP
  rw [Real.log_rpow ht0] at hP
  change Real.log (2+v)≤Real.log (2+v0)+1000*(t^(1/1000:ℝ)-1)
  linarith

/-- The local scale inequality propagates to all larger v once its
reference bracket envelope has reached 1000. The constants A,B are
the two v-independent logarithms in Peng's equation (19). -/
theorem compact_peng_scale_propagate (v v0 A B C P:ℝ)
    (hv0:0<v0) (hv:v0≤v) (hC:1000≤C) (hP:0≤P)
    (hbase:A+B+Real.log (2+v0)≤C)
    (hbudget:P*C≤v0^(1/1000:ℝ)) :
    P*(A+B+Real.log (2+v))≤v^(1/1000:ℝ) := by
  let t:=v/v0
  have ht:1≤t:=(le_div_iff₀ hv0).2 (by simpa using hv)
  have ht0:0<t:=by linarith
  have htp:1≤t^(1/1000:ℝ):=by
    exact Real.one_le_rpow ht (by norm_num)
  have hg:=compact_peng_log_growth v v0 hv0 hv
  have hB:A+B+Real.log (2+v)≤C*t^(1/1000:ℝ):=by
    change _≤C*t^(1/1000:ℝ)
    change Real.log (2+v)≤Real.log (2+v0)+1000*(t^(1/1000:ℝ)-1) at hg
    nlinarith [mul_nonneg (show 0≤C-1000 by linarith) (show 0≤t^(1/1000:ℝ)-1 by linarith)]
  calc
    _ ≤ P*(C*t^(1/1000:ℝ)) := mul_le_mul_of_nonneg_left hB hP
    _ = P*C*t^(1/1000:ℝ) := by ring
    _ ≤ v0^(1/1000:ℝ)*t^(1/1000:ℝ) := mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = v^(1/1000:ℝ) := by
      rw [←Real.mul_rpow hv0.le ht0.le]
      congr 1
      dsimp [t]
      field_simp

#print axioms compact_peng_log_growth
#print axioms compact_peng_scale_propagate
end Erdos287.CompactPole
