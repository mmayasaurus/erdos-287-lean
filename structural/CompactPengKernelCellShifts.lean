import CompactPengKernelFirstCell
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
/-- Actual tensor partition cells are exactly the regularized cells with
these shifts on the positive orthant, including the first cell. -/
def compactCellA (j:ℕ):ℝ := -(j:ℝ)
def compactCellC (j:ℕ):ℝ := if j=0 then 2 else 1-(j:ℝ)
theorem compact_cell_shifts_agree (u:ℝ→ℝ) (h t:ℝ) (j:ℕ)
    (hh:0<h) (ht:0≤t) (hStart:∀ x≤0,u x=1) (hEnd:∀ x≥1,u x=0) :
    kernelSafeCell u h (compactCellA j) (compactCellC j) t = cutoffCell u j (t/h)*(1/(1+t/h)) :=by
  by_cases hj:j=0
  · subst j
    simpa [compactCellA,compactCellC,kernelFirstSafeCell] using kernel_first_safe_agrees u h t hh hStart hEnd ht
  · rw [kernel_safe_cell_agrees u h _ _ t hh hStart ht]
    unfold compactCellA compactCellC cutoffCell
    rw [if_neg hj,if_neg hj]
    congr 1
    congr 1 <;> congr 1 <;> ring

theorem compact_cell_shifts_endpoint (k:ℕ) (h:ℝ) (hh:0<h) (i:Fin k)
    (hb:(k:ℝ)*h≤1) : 1≤1/h+compactCellA i ∧ 1≤1/h+compactCellC i :=by
  have hK:(k:ℝ)≤1/h:=(le_div_iff₀ hh).2 hb
  have hi:(i:ℝ)+1≤k:=by exact_mod_cast Nat.succ_le_of_lt i.isLt
  constructor
  · unfold compactCellA;linarith
  · unfold compactCellC
    split <;> linarith
#print axioms compact_cell_shifts_agree
#print axioms compact_cell_shifts_endpoint
end
end Erdos287.CompactPole
