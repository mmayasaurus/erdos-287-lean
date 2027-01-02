import CompactPengKernelScaledMoments
import CompactPengKernelCellShifts
import CompactPengActualCellGram
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Interval
set_option maxHeartbeats 1000000
/-- The marked primitive at zero is exactly the physical positive-axis
cell integral. The upper endpoint may be arbitrary above the support. -/
theorem compact_primitive_zero_integral (f u:ℝ→ℝ) (h b:ℝ) (hh:0<h) (hb:0≤b)
    (hStart:∀ t≤0,u t=1) (hf:Continuous f) (hEnd:∀ t≥b,f t=0) :
    kernelExtPrimitive f u h b 0=∫ t in Ioi (0:ℝ),f t:=by
  rw [kernel_ext_primitive_right f u h b 0 hh hStart le_rfl,intervalIntegral.integral_of_le hb]
  have he:(∫ t in Ioi (0:ℝ),f t) = ∫ t in Ioc (0:ℝ) b,f t:=by
    rw [←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact Eventually.of_forall fun t=>by
      by_cases ht:0<t
      · by_cases htb:t≤b
        · simp [ht,htb]
        · simp [ht,htb,hEnd t (le_of_lt (lt_of_not_ge htb))]
      · simp [ht]
  exact he.symm

/-- Integrate one finite tensor product over the vacant coordinates.
The factor at each vacant coordinate is the actual primitive at zero. -/
theorem compact_physical_marginal_term (m r:ℕ) (f:Fin (m+r)→ℝ→ℝ) (P:Fin (m+r)→ℝ)
    (hP:∀ i:Fin r,P (Fin.natAdd m i)=∫ t in Ioi (0:ℝ),f (Fin.natAdd m i) t)
    (x:Fin m→ℝ) :
    (∫ y:Fin r→ℝ,∏ i:Fin (m+r),f i (Fin.append x y i)
       ∂Measure.pi (fun _:Fin r=>volume.restrict (Ioi (0:ℝ)))) =
    (∏ i:Fin m,f (Fin.castAdd r i) (x i))*(∏ i:Fin r,P (Fin.natAdd m i)) :=by
  simp_rw [Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  rw [integral_const_mul]
  have he:=integral_fintype_prod_eq_prod (μ:=fun _:Fin r=>volume.restrict (Ioi (0:ℝ))) (fun i:Fin r=>f (Fin.natAdd m i))
  rw [he]
  simp_rw [hP]
#print axioms compact_primitive_zero_integral
#print axioms compact_physical_marginal_term
end
end Erdos287.CompactPole
