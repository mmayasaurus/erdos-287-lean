import TargetGridBracket
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tg_floor_sum : (∑ d∈tgBase,1000000000/d)=1000077430 := by decide +kernel
theorem tg_base_card : tgBase.card=346 := by decide +kernel
theorem tg_base_pos : ∀ d∈tgBase,0 < d := by
  intro d hd
  have h := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).1).1
  omega
theorem tg_brackets_one : 1 < tgMass ∧ tgMass-4524*(1/21621600:ℚ) < 1 := by
  obtain ⟨hl,hu⟩:=floor_reciprocal_sum_bounds tgBase 1000000000 (by decide) tg_base_pos
  rw [tg_floor_sum] at hl hu
  rw [tg_base_card] at hu
  change 1 < (∑ d∈tgBase,(1:ℚ)/d) ∧ (∑ d∈tgBase,(1:ℚ)/d)-4524*(1/21621600:ℚ) < 1
  norm_num at hl hu ⊢
  constructor <;> linarith
#print axioms tg_brackets_one
end Erdos287
