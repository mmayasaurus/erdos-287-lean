import QuadJunction
import HighCycleResidual
namespace QuadJunctionMenu
open QuadJunctionData HighCycleResidual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def m25 := menu 25 2 [10,20,15,5,5,14,5,2] [1,2,4,6]
def m49 := menu 49 28 [42,14,42,28,14] [0,3,4]
def m11 := menu 11 3 [9,7,10,4,2] [1,2,3]
def m13 := menu 13 7 [5,1,4,2,7,6] [3,4,5]
def ok25 (m : ℕ) : Bool := m25.contains (projMask m [0,1,2,3])
def ok49 (m : ℕ) : Bool := m49.contains (projMask m [0,4,3])
def ok11 (m : ℕ) : Bool := m11.contains (projMask m [1,2,4])
def ok13 (m : ℕ) : Bool := m13.contains (projMask m [2,4,3])
theorem all_four_fail : (List.range 32).filter (fun m => ok25 m && ok49 m && ok11 m && ok13 m)=[] := by decide +kernel
theorem proper_triples_survive :
    (ok49 29 && ok11 29 && ok13 29)=true ∧
    (ok25 28 && ok11 28 && ok13 28)=true ∧
    (ok25 10 && ok49 10 && ok13 10)=true ∧
    (ok25 21 && ok49 21 && ok11 21)=true := by decide +kernel
#print axioms all_four_fail
#print axioms proper_triples_survive
end QuadJunctionMenu
