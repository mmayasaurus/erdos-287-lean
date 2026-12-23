module
public import ExactCountSound
@[expose] public section
namespace Erdos287
/-- The sums of a power-of-two chain of length k are exactly the
multiples of its base, in increasing binary order. -/
def doublingWeights (a : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => doublingWeights a k ++ [a*2^k]
theorem allSubsetSums_append (xs ys : List Nat) :
    allSubsetSums (xs++ys) =
      (allSubsetSums xs).flatMap (fun x => (allSubsetSums ys).map (x+·)) := by
  induction xs with
  | nil => simp [allSubsetSums]
  | cons x xs ih =>
    simp only [List.cons_append,allSubsetSums,ih,List.flatMap_append,List.map_append]
    congr 1
    rw [List.flatMap_map,List.map_flatMap]
    congr 1
    funext y
    rw [List.map_map]
    congr 1
    funext z
    simp [Function.comp_def,Nat.add_assoc]
#print axioms allSubsetSums_append
end Erdos287
namespace Erdos287
theorem flatMap_pair_perm (a : Nat) (xs : List Nat) :
    (xs.flatMap (fun x => [x,x+a])).Perm (xs++xs.map (·+a)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.cons_append,List.map_cons]
    apply List.Perm.cons
    have h := List.Perm.cons (x+a) ih
    apply h.trans
    simpa only [List.cons_append,List.singleton_append,List.append_assoc,List.nil_append] using
      (List.perm_append_singleton (x+a) xs |>.symm |>.append_right (xs.map (·+a)))

/-- Every integer below 2^k has exactly one choice of its k binary digits. -/
theorem doubling_multiset (a k : Nat) :
    (allSubsetSums (doublingWeights a k)).Perm ((List.range (2^k)).map (a*·)) := by
  induction k with
  | zero => simp [doublingWeights,allSubsetSums,List.range_succ]
  | succ k ih =>
    rw [doublingWeights,allSubsetSums_append]
    have he : allSubsetSums [a*2^k]=[0,a*2^k] := by simp [allSubsetSums]
    rw [he]
    have hp := ih.flatMap_right (fun x => [x,x+a*2^k])
    simp only [List.map_cons,List.map_nil,Nat.add_zero]
    apply hp.trans
    apply (flatMap_pair_perm _ _).trans
    rw [Nat.pow_succ,Nat.mul_two,List.range_add]
    simp only [List.map_append,List.map_map]
    apply List.Perm.of_eq
    congr 1
    congr 1
    funext i
    simp [Function.comp_def,Nat.mul_add,Nat.add_comm]
#print axioms doubling_multiset
end Erdos287
namespace Erdos287
/-- Two injective doubling chains need not yield an odd target count
when combined. The weights 6,3,2,1 have reciprocal cofactors 1,2,3,6
after clearing 6, and target 3 has exactly two witnesses. -/
theorem doubling_chains_even (p : Nat) (hp : 12<p) :
    residueCount p 3 (allSubsetSums [6,3,2,1])=2 := by
  have he : allSubsetSums [6,3,2,1] = [0,1,2,3,3,4,5,6,6,7,8,9,9,10,11,12] := by decide
  rw [he]
  simp [residueCount,Nat.mod_eq_of_lt (by omega : 0<p),
    Nat.mod_eq_of_lt (by omega : 1<p),
    Nat.mod_eq_of_lt (by omega : 2<p),
    Nat.mod_eq_of_lt (by omega : 3<p),
    Nat.mod_eq_of_lt (by omega : 4<p),
    Nat.mod_eq_of_lt (by omega : 5<p),
    Nat.mod_eq_of_lt (by omega : 6<p),
    Nat.mod_eq_of_lt (by omega : 7<p),
    Nat.mod_eq_of_lt (by omega : 8<p),
    Nat.mod_eq_of_lt (by omega : 9<p),
    Nat.mod_eq_of_lt (by omega : 10<p),
    Nat.mod_eq_of_lt (by omega : 11<p),
    Nat.mod_eq_of_lt hp]
#print axioms doubling_chains_even
end Erdos287
