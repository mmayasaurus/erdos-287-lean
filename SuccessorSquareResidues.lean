module

public import SuccessorSquare

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem successorP2 : powModFuel 3 successorSquareP 1800 (successorSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 3 successorSquareP 1800 ((successorSquareP-1)/2) + successorSquareP)-1) successorSquareP = 1 := by decide +kernel
theorem successorP5 : powModFuel 2 successorSquareP 1800 (successorSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 successorSquareP 1800 ((successorSquareP-1)/5) + successorSquareP)-1) successorSquareP = 1 := by decide +kernel
theorem successorP11 : powModFuel 2 successorSquareP 1800 (successorSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 successorSquareP 1800 ((successorSquareP-1)/11) + successorSquareP)-1) successorSquareP = 1 := by decide +kernel
theorem successorP14127637 : powModFuel 2 successorSquareP 1800 (successorSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 successorSquareP 1800 ((successorSquareP-1)/14127637) + successorSquareP)-1) successorSquareP = 1 := by decide +kernel
theorem successorQ2 : powModFuel 7 successorSquareQ 3600 (successorSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 7 successorSquareQ 3600 ((successorSquareQ-1)/2) + successorSquareQ)-1) successorSquareQ = 1 := by decide +kernel
theorem successorQ5 : powModFuel 5 successorSquareQ 3600 (successorSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 5 successorSquareQ 3600 ((successorSquareQ-1)/5) + successorSquareQ)-1) successorSquareQ = 1 := by decide +kernel
theorem successorQ11 : powModFuel 3 successorSquareQ 3600 (successorSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 3 successorSquareQ 3600 ((successorSquareQ-1)/11) + successorSquareQ)-1) successorSquareQ = 1 := by decide +kernel
theorem successorQ14127637 : powModFuel 2 successorSquareQ 3600 (successorSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 successorSquareQ 3600 ((successorSquareQ-1)/14127637) + successorSquareQ)-1) successorSquareQ = 1 := by decide +kernel
end Erdos287
