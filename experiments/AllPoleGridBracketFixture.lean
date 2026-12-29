import TargetGridBracket
import AllPoleGridData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem ap_floor_sum : (∑ d∈apBase,10000000000/d)=10004385246 := by decide +kernel
theorem ap_base_card : apBase.card=371 := by decide +kernel
theorem ap_base_pos : ∀ d∈apBase,0 < d := by
  intro d hd
  have h := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).1).1
  omega
theorem ap_brackets_one : 1 < apMass ∧ apMass-182*(1/43680:ℚ) < 1 := by
  obtain ⟨hl,hu⟩:=floor_reciprocal_sum_bounds apBase 10000000000 (by decide) ap_base_pos
  rw [ap_floor_sum] at hl hu
  rw [ap_base_card] at hu
  change 1 < (∑ d∈apBase,(1:ℚ)/d) ∧ (∑ d∈apBase,(1:ℚ)/d)-182*(1/43680:ℚ) < 1
  norm_num at hl hu ⊢
  constructor <;> linarith
#print axioms ap_brackets_one
end Erdos287
