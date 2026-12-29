import TargetGridBracket
import LargePoleGridData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem lp_floor_sum : (∑ d∈lpBase,10000000000/d)=10000284140 := by decide +kernel
theorem lp_base_card : lpBase.card=824 := by decide +kernel
theorem lp_base_pos : ∀ d∈lpBase,0 < d := by
  intro d hd
  have h := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).1).1
  omega
theorem lp_brackets_one : 1 < lpMass ∧ lpMass-21077*(1/3326400:ℚ) < 1 := by
  obtain ⟨hl,hu⟩:=floor_reciprocal_sum_bounds lpBase 10000000000 (by decide) lp_base_pos
  rw [lp_floor_sum] at hl hu
  rw [lp_base_card] at hu
  change 1 < (∑ d∈lpBase,(1:ℚ)/d) ∧ (∑ d∈lpBase,(1:ℚ)/d)-21077*(1/3326400:ℚ) < 1
  norm_num at hl hu ⊢
  constructor <;> linarith
#print axioms lp_brackets_one
end Erdos287
