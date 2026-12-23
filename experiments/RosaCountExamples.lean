module
public import DeletionCountDP
@[expose] public section
namespace Erdos287
/-- Computation of cyclic subset counts by exact fixed-width packed addition.
These are standalone finite checks inspired by Rosa, not an all-scale proof. -/
def rowCnt (p : Nat) (cs req : List Nat) (target : Nat) : Nat :=
  let bits := cs.length+1
  let f := cs.filter (fun c => !(req.contains c))
  let w := f.map (fun j => j^(p-2)%p)
  ((countPacked p bits w) >>> (bits*(target%p))) &&& (2^bits-1)
def a331 := rowCnt 331 (List.range' 2 16) [2,9,14]
def a23 := rowCnt 23 (List.range' 5 10) [6,7,8]
theorem rosa331_true : a331 241 = 34 := by decide +kernel
theorem rosa331_false : a331 (241-154) + a331 ((241+154)%331) = a331 241 := by decide +kernel
theorem rosa23_true : a23 6 = 0 := by decide +kernel
theorem rosa23_false : a23 4 + a23 8 = 2 := by decide +kernel
def positivePair (s : Nat) : Nat := a331 ((241+331-s)%331)+a331 ((241+s)%331)
theorem rosa331_optimal_examples :
    a331 241 + positivePair 38 + positivePair 116 = positivePair 77 + positivePair 105 ∧
    a331 241 + positivePair 38 + positivePair 144 = positivePair 77 + positivePair 104 := by decide +kernel
#print axioms rosa331_true
#print axioms rosa331_false
#print axioms rosa23_true
#print axioms rosa23_false
#print axioms rosa331_optimal_examples
end Erdos287
