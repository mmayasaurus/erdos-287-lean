import CompactPengActualPoleMoment
import CompactPengMellinTensorCoeff
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
/-- The actual primitive vanishes beyond 1. This creates a genuinely finite
coefficient support even when initially expressed by an infinite Dirichlet expansion. -/
theorem compact_joint_primitive_zero_above (n:ℕ) (u:ℝ→ℝ) (h:ℝ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (he:∀ t≥1,u t=0) (j:Fin (n+2)) (t:ℝ) (ht:1≤t) :
    kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t=0:=by
  have hcap':((n+2:ℕ):ℝ)*h≤1:=by simpa only [Nat.cast_add,Nat.cast_ofNat] using hcap
  obtain ⟨ha,hb⟩:=compact_cell_shifts_endpoint (n+2) h hh j hcap'
  have hEnd:=compact_safe_cell_end u h (compactCellA j) (compactCellC j) 1 hh he ha hb
  have hI:(∫ x in t..1,compactPhysicalCell u h j x)=∫ x in t..1,(0:ℝ):=by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_ge ht] at hx
    exact hEnd x hx.1
  simp [kernelExtPrimitive,hI]

def compactJointRealCoefficient (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (d:Fin (n+2)→ℕ):ℝ :=
  ∑ j∈compactJointAdmissible n h δ,∏ i,(ArithmeticFunction.moebius (d i):ℝ)*
       kernelExtPrimitive (compactPhysicalCell u h (j i)) u h 1 (Real.log (d i)/Real.log N)

theorem compact_joint_coefficient_supported (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0)
    (d:Fin (n+2)→ℕ) (i:Fin (n+2)) (hd:N≤(d i:ℝ)):
    compactJointRealCoefficient n u h δ N d=0:=by
  have hlog:Real.log N≤Real.log (d i):=Real.log_le_log (by linarith) hd
  have ht:1≤Real.log (d i)/Real.log N:=(le_div_iff₀ (Real.log_pos hN)).2 (by simpa using hlog)
  unfold compactJointRealCoefficient
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [compact_joint_primitive_zero_above n u h hh hcap he (j i) _ ht,mul_zero]
#print axioms compact_joint_primitive_zero_above
#print axioms compact_joint_coefficient_supported
end
end Erdos287.CompactPole
