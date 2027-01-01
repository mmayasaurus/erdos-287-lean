import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287.CompactPole
/-- Smooth partition increments used in Peng's kernel, with index 0
handled separately. -/
def cutoffCell (u:ℝ→ℝ) (j:ℕ) (x:ℝ) : ℝ :=
  if j=0 then u x else u (x-j)-u (x-j+1)

theorem cutoffCell_nonneg (u:ℝ→ℝ) (hu:Antitone u) (h0:∀ x,0≤u x)
    (j:ℕ) (x:ℝ) : 0≤cutoffCell u j x := by
  unfold cutoffCell
  split
  · exact h0 _
  · exact sub_nonneg.mpr (hu (by linarith))

theorem cutoffCell_sum (u:ℝ→ℝ) (n:ℕ) (x:ℝ) :
    ∑ j∈Finset.range (n+1),cutoffCell u j x = u (x-n) := by
  induction n with
  | zero => simp [cutoffCell]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, cutoffCell,if_neg (by omega)]
    push_cast
    congr 1
    <;> ring

theorem cutoffCell_exact_partition (u:ℝ→ℝ) (n:ℕ) (x:ℝ)
    (hu:∀ t≤0,u t=1) (hx:x≤n) :
    ∑ j∈Finset.range (n+1),cutoffCell u j x=1 := by
  rw [cutoffCell_sum]
  exact hu _ (by linarith)

theorem cutoffCell_local (u:ℝ→ℝ) (hu0:∀ t≤0,u t=1)
    (hu1:∀ t≥1,u t=0)
    {j:ℕ} {x:ℝ} (hx:0≤x) (hn:cutoffCell u j x≠0) :
    (j:ℝ)+1<x+2 ∧ x<(j:ℝ)+1 := by
  by_cases hj:j=0
  · subst j
    simp [cutoffCell] at hn
    constructor
    · simp; linarith
    · by_contra! h
      exact hn (hu1 _ (by linarith))
  · unfold cutoffCell at hn
    rw [if_neg hj] at hn
    constructor
    · by_contra! h
      have h1:=hu0 (x-j) (by linarith)
      have h2:=hu0 (x-j+1) (by linarith)
      exact hn (by rw [h1,h2]; norm_num)
    · by_contra! h
      have h1:=hu1 (x-j) (by linarith)
      have h2:=hu1 (x-j+1) (by linarith)
      exact hn (by rw [h1,h2]; norm_num)

#print axioms cutoffCell_nonneg
#print axioms cutoffCell_sum
#print axioms cutoffCell_exact_partition
#print axioms cutoffCell_local
end Erdos287.CompactPole
