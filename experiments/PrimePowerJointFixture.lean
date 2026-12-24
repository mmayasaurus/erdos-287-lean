module
public import Window
public import Mathlib.Tactic
public import Mathlib.Data.List.Sublists
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def ppowerFixture (xs : List ℕ) : Bool :=
  xs.head? == some 2 && xs.getLast? == some 11 &&
    ((xs.zip xs.tail).all (fun p => p.1 < p.2 && p.2 ≤ p.1+2))
def ppowerNumer (xs : List ℕ) : ℕ := (xs.map (fun d => 27720/d)).sum

theorem prime_power_joint_fixture :
    (((List.range' 2 10).sublists.filter ppowerFixture).all
      (fun xs => ppowerNumer xs % 40 != 0)) = true ∧
    ppowerFixture [2,3,5,6,7,9,11] = true ∧
    ppowerNumer [2,3,5,6,7,9,11] % 8 = 0 ∧
    ppowerFixture [2,3,4,6,7,8,9,11] = true ∧
    ppowerNumer [2,3,4,6,7,8,9,11] % 5 = 0 ∧
    ppowerFixture [2,3,4,6,7,9,11] = true ∧
    ppowerNumer [2,3,4,6,7,9,11] % 10 = 0 := by decide +kernel
#print axioms prime_power_joint_fixture
end Erdos287
