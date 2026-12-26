import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Count consecutive selected flags both true. -/
def adjacentGoodCount : List Bool→ℕ
  | [] | [_] => 0
  | x::y::xs => (if x&&y then 1 else 0)+adjacentGoodCount (y::xs)

def trueCount : List Bool→ℕ
  | []=>0
  | x::xs=>(if x then 1 else 0)+trueCount xs

/-- At most two neighboring good sites can be lost to each bad site
    (and endpoints contribute one). A strengthened induction retains
    the first flag boundary. -/
theorem adjacent_good_count_bound_aux (xs : List Bool) :
    2*trueCount xs≤xs.length+adjacentGoodCount xs+
      (if xs.headD false then 1 else 0) := by
  induction xs with
  | nil => simp [trueCount,adjacentGoodCount]
  | cons x xs ih =>
    cases xs with
    | nil => cases x <;> simp [trueCount,adjacentGoodCount]
    | cons y ys =>
      cases x <;> cases y <;>
        simp [trueCount,adjacentGoodCount,List.headD] at ih ⊢ <;> omega

theorem adjacent_good_count_bound (xs : List Bool) :
    2*trueCount xs≤xs.length+adjacentGoodCount xs+1 := by
  have hh:=adjacent_good_count_bound_aux xs
  split at hh <;> omega

/-- The gap-two support-pair bound is valid for an arbitrary
    property of the selected denominators. -/
theorem support_rank_adjacent_budget (xs : List ℕ) (P : ℕ→Bool) (B : ℕ)
    (h : adjacentGoodCount (xs.map P)≤B) :
    2*trueCount (xs.map P)≤xs.length+B+1 := by
  have hh:=adjacent_good_count_bound (xs.map P)
  simp only [List.length_map] at hh
  omega

#print axioms adjacent_good_count_bound
#print axioms support_rank_adjacent_budget
end Erdos287
