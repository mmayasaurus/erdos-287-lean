module

public import ThirdSquare

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem thirdP2 : powModFuel 13 thirdSquareP 1800 (thirdSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 13 thirdSquareP 1800 ((thirdSquareP-1)/2) + thirdSquareP)-1) thirdSquareP = 1 := by decide +kernel
theorem thirdP3 : powModFuel 2 thirdSquareP 1800 (thirdSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 thirdSquareP 1800 ((thirdSquareP-1)/3) + thirdSquareP)-1) thirdSquareP = 1 := by decide +kernel
theorem thirdP5 : powModFuel 2 thirdSquareP 1800 (thirdSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 thirdSquareP 1800 ((thirdSquareP-1)/5) + thirdSquareP)-1) thirdSquareP = 1 := by decide +kernel
theorem thirdP67 : powModFuel 2 thirdSquareP 1800 (thirdSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 thirdSquareP 1800 ((thirdSquareP-1)/67) + thirdSquareP)-1) thirdSquareP = 1 := by decide +kernel
theorem thirdP630613 : powModFuel 2 thirdSquareP 1800 (thirdSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 thirdSquareP 1800 ((thirdSquareP-1)/630613) + thirdSquareP)-1) thirdSquareP = 1 := by decide +kernel
theorem thirdQ2 : powModFuel 7 thirdSquareQ 3600 (thirdSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 7 thirdSquareQ 3600 ((thirdSquareQ-1)/2) + thirdSquareQ)-1) thirdSquareQ = 1 := by decide +kernel
theorem thirdQ3 : powModFuel 2 thirdSquareQ 3600 (thirdSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 thirdSquareQ 3600 ((thirdSquareQ-1)/3) + thirdSquareQ)-1) thirdSquareQ = 1 := by decide +kernel
theorem thirdQ5 : powModFuel 2 thirdSquareQ 3600 (thirdSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 thirdSquareQ 3600 ((thirdSquareQ-1)/5) + thirdSquareQ)-1) thirdSquareQ = 1 := by decide +kernel
theorem thirdQ67 : powModFuel 2 thirdSquareQ 3600 (thirdSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 thirdSquareQ 3600 ((thirdSquareQ-1)/67) + thirdSquareQ)-1) thirdSquareQ = 1 := by decide +kernel
theorem thirdQ630613 : powModFuel 2 thirdSquareQ 3600 (thirdSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 thirdSquareQ 3600 ((thirdSquareQ-1)/630613) + thirdSquareQ)-1) thirdSquareQ = 1 := by decide +kernel
end Erdos287
