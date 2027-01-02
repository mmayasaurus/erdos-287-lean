import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries
import Mathlib.Tactic
open MeasureTheory Set
namespace Erdos287.CompactPole
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

/-- The real majorant only needs the elementary integral test,
rather than a complex zeta estimate. -/
theorem compact_rpow_series_bound {ε:ℝ} (hε:0<ε) :
    (∑' n:ℕ,(n:ℝ)^(-1-ε))≤2+ε⁻¹ := by
  let f:ℝ→ℝ:=fun x=>x^(-1-ε)
  have ha:AntitoneOn f (Ici (1:ℝ)):=by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [show 1≤x from hx]) hxy (by linarith)
  have hi:IntegrableOn f (Ioi (1:ℝ)):=integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have ht:=ha.tsum_comp_add_le_integral 1 hi (fun x hx=>by dsimp [f]; exact Real.rpow_nonneg (by linarith [show (1:ℝ)<x from hx]) _)
  have hInt:(∫ x in Ioi (1:ℝ),f x)=ε⁻¹:=by
    unfold f
    rw [integral_Ioi_rpow_of_lt (by linarith : -1-ε < -1) zero_lt_one]
    simp only [Real.one_rpow]
    rw [show -1-ε+1 = -ε by ring]; field_simp
  change (∑' n:ℕ,f (n+1+1:ℕ))≤∫ x in Ioi (1:ℝ),f x at ht
  rw [hInt] at ht
  have hs:Summable (fun n:ℕ=>(n:ℝ)^(-1-ε)):=Real.summable_nat_rpow.mpr (by linarith)
  have hshift:=hs.sum_add_tsum_nat_add 2
  calc
    _=(∑ i ∈ Finset.range 2,(i:ℝ)^(-1-ε)) + ∑' n:ℕ,((n+2:ℕ):ℝ)^(-1-ε):=hshift.symm
    _≤2+ε⁻¹:=by
      have htail:(∑' n:ℕ,((n+2:ℕ):ℝ)^(-1-ε))≤ε⁻¹:=by simpa [f,Nat.add_assoc] using ht
      have hfirst:(∑ i ∈ Finset.range 2,(i:ℝ)^(-1-ε))≤2:=by
        simp [Finset.sum_range_succ,Real.zero_rpow (by linarith : -1-ε≠0)]
      linarith

#print axioms compact_rpow_series_bound
end Erdos287.CompactPole
