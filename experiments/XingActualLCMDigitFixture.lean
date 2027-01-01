import XingSignedRowActualLCMDigits
namespace Erdos287
open scoped BigOperators
open Classical
noncomputable section
/-- The cofactors 11 and 12 have common multiple 132. The old magnitude
test fails (12≥11); the extra p-adic digit permits 12<121. -/
theorem xing_actual_lcm_digit_fixture (K:ℕ) (hK:¬11∣K):
    ¬(xingSignedGridMass {121,132} (fun n=>decide (n=121))).den∣K:=by
  intro hgrid
  have hz:=xing_signed_row_actual_common {121,132} (fun n=>decide (n=121)) 11 1 1 K 132 11 1
    (by norm_num) (by norm_num)
    (by intro n hn; simp at hn; rcases hn with rfl|rfl <;> norm_num)
    (by simpa using hK) (by norm_num) (by norm_num) (by norm_num)
    (by intro n hn h; simp at hn; rcases hn with rfl|rfl <;> norm_num)
    (by intro n hn h; simp at hn; rcases hn with rfl|rfl <;> norm_num)
    (by decide) (by decide) (by norm_num) hgrid
  have hfilter:({121,132}:Finset ℕ).filter (fun n=>11^1∣n)={121,132}:=by decide
  rw [hfilter] at hz
  norm_num [xingSignedGridMass,Finset.sum_insert] at hz
#print axioms xing_actual_lcm_digit_fixture
end
end Erdos287
