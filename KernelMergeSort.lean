module

public import CofactorSplitResidue

@[expose] public section

namespace Erdos287

def mergeFuel : Nat → List Nat → List Nat → List Nat
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => xs ++ ys
  | n+1, a::as, b::bs =>
      if a ≤ b then a :: mergeFuel n as (b::bs)
      else b :: mergeFuel n (a::as) bs

theorem mergeFuel_eq (n : Nat) (xs ys : List Nat) (h : xs.length + ys.length ≤ n) :
    mergeFuel n xs ys = xs.merge ys (fun a b => decide (a ≤ b)) := by
  induction n generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp_all [mergeFuel]
  | succ n ih =>
    cases xs with
    | nil => simp [mergeFuel]
    | cons a as =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons b bs =>
        rw [mergeFuel, List.cons_merge_cons]
        by_cases hab : a ≤ b
        · simp only [hab, decide_true, if_true]
          rw [ih _ _ (by simp only [List.length_cons] at *; omega)]
        · simp only [hab, decide_false, Bool.false_eq_true, if_false]
          rw [ih _ _ (by simp only [List.length_cons] at *; omega)]

def kernelMerge (xs ys : List Nat) := mergeFuel (xs.length+ys.length) xs ys

theorem kernelMerge_eq (xs ys : List Nat) :
    kernelMerge xs ys = xs.merge ys (fun a b => decide (a ≤ b)) :=
  mergeFuel_eq _ _ _ (Nat.le_refl _)

def mergeRunPairs : List (List Nat) → List (List Nat)
  | a::b::xs => kernelMerge a b :: mergeRunPairs xs
  | xs => xs

def sortRuns : Nat → List (List Nat) → List Nat
  | _, [] => []
  | _, [a] => a
  | 0, xs => xs.flatten
  | n+1, xs => sortRuns n (mergeRunPairs xs)

def kernelSort (fuel : Nat) (xs : List Nat) := sortRuns fuel (xs.map fun x => [x])

theorem mem_mergeRunPairs (x : Nat) (xs : List (List Nat)) :
    x ∈ (mergeRunPairs xs).flatten ↔ x ∈ xs.flatten := by
  match xs with
  | [] => simp [mergeRunPairs]
  | [a] => simp [mergeRunPairs]
  | a::b::bs =>
    simp only [mergeRunPairs,List.flatten_cons,List.mem_append,kernelMerge_eq,List.mem_merge]
    rw [mem_mergeRunPairs x bs]
    exact or_assoc

theorem mem_sortRuns (f x : Nat) (xs : List (List Nat)) :
    x ∈ sortRuns f xs ↔ x ∈ xs.flatten := by
  induction f generalizing xs with
  | zero => cases xs with
    | nil => simp [sortRuns]
    | cons a as => cases as <;> simp [sortRuns]
  | succ f ih => cases xs with
    | nil => simp [sortRuns]
    | cons a as => cases as with
      | nil => simp [sortRuns]
      | cons b bs =>
        simpa only [sortRuns,ih] using mem_mergeRunPairs x (a::b::bs)

theorem mem_kernelSort (f x : Nat) (xs : List Nat) :
    x ∈ kernelSort f xs ↔ x ∈ xs := by
  rw [kernelSort, mem_sortRuns]
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

#print axioms mem_kernelSort
end Erdos287
