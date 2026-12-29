import TargetGridPoleRepair
import TargetGridBracket
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem tg_repair_floor_sum : (∑ d∈tgRepairBase,10000000000/d)=10002057065 := by decide +kernel
theorem tg_repair_card : tgRepairBase.card=348 := by decide +kernel
theorem tg_repair_base_pos : ∀ d∈tgRepairBase,0 < d := by
  intro d hd
  have h := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).1).1
  omega
theorem tg_repair_brackets : 1 < tgRepairMass ∧ tgRepairMass-4524*(1/21621600:ℚ) < 1 := by
  obtain ⟨hl,hu⟩:=floor_reciprocal_sum_bounds tgRepairBase 10000000000 (by decide) tg_repair_base_pos
  rw [tg_repair_floor_sum] at hl hu
  rw [tg_repair_card] at hu
  change 1 < (∑ d∈tgRepairBase,(1:ℚ)/d) ∧ (∑ d∈tgRepairBase,(1:ℚ)/d)-4524*(1/21621600:ℚ) < 1
  norm_num at hl hu ⊢
  constructor <;> linarith
#print axioms tg_repair_brackets
end Erdos287
