module
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace Erdos287
/-- Compared with the uniform square-root atom, these exact
probability masses are strictly smaller. Squaring avoids radicals. -/
theorem multi_majorant_atoms :
    (0:ℚ)<5571443/20000000 ∧ (5571443/20000000:ℚ)^2<1/8 ∧
    (0:ℚ)<224807/781250 ∧ (224807/781250:ℚ)^2<1/8 ∧
    (0:ℚ)<192059/1250000 ∧ (192059/1250000:ℚ)^2<1/14 := by norm_num
#print axioms multi_majorant_atoms
end Erdos287
