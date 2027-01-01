import Mathlib.Tactic
namespace Erdos287.CompactPole
/-- The rendered PDF of Peng Lemma 4.1 uses 4 δ², not 4 δ.
The actual 26-group parameters satisfy the stated level budget. -/
theorem peng26_actual_level_fits :
    (5399/10000:ℚ)+4*(1/3200)^2<27/50 := by norm_num

theorem peng26_actual_level_exact :
    (5399/10000:ℚ)+4*(1/3200)^2=539900390625/1000000000000 := by norm_num

theorem peng145_actual_level_fits :
    (53835/100000:ℚ)+4*(1/1000000)^2<5384/10000 := by norm_num
#print axioms peng26_actual_level_fits
#print axioms peng26_actual_level_exact
#print axioms peng145_actual_level_fits
end Erdos287.CompactPole
