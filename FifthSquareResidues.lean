module

public import FifthSquare

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fifthP2 : powModFuel 3 fifthSquareP 1800 (fifthSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 3 fifthSquareP 1800 ((fifthSquareP-1)/2) + fifthSquareP)-1) fifthSquareP = 1 := by decide +kernel
theorem fifthP23 : powModFuel 2 fifthSquareP 1800 (fifthSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 fifthSquareP 1800 ((fifthSquareP-1)/23) + fifthSquareP)-1) fifthSquareP = 1 := by decide +kernel
theorem fifthP83 : powModFuel 2 fifthSquareP 1800 (fifthSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 fifthSquareP 1800 ((fifthSquareP-1)/83) + fifthSquareP)-1) fifthSquareP = 1 := by decide +kernel
theorem fifthP220931 : powModFuel 2 fifthSquareP 1800 (fifthSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 fifthSquareP 1800 ((fifthSquareP-1)/220931) + fifthSquareP)-1) fifthSquareP = 1 := by decide +kernel
theorem fifthQ2 : powModFuel 11 fifthSquareQ 3600 (fifthSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 11 fifthSquareQ 3600 ((fifthSquareQ-1)/2) + fifthSquareQ)-1) fifthSquareQ = 1 := by decide +kernel
theorem fifthQ23 : powModFuel 2 fifthSquareQ 3600 (fifthSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 fifthSquareQ 3600 ((fifthSquareQ-1)/23) + fifthSquareQ)-1) fifthSquareQ = 1 := by decide +kernel
theorem fifthQ83 : powModFuel 2 fifthSquareQ 3600 (fifthSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 fifthSquareQ 3600 ((fifthSquareQ-1)/83) + fifthSquareQ)-1) fifthSquareQ = 1 := by decide +kernel
theorem fifthQ220931 : powModFuel 2 fifthSquareQ 3600 (fifthSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 fifthSquareQ 3600 ((fifthSquareQ-1)/220931) + fifthSquareQ)-1) fifthSquareQ = 1 := by decide +kernel
end Erdos287
