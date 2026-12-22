module

public import FourthSquare

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fourthP2 : powModFuel 3 fourthSquareP 1800 (fourthSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 3 fourthSquareP 1800 ((fourthSquareP-1)/2) + fourthSquareP)-1) fourthSquareP = 1 := by decide +kernel
theorem fourthP47 : powModFuel 2 fourthSquareP 1800 (fourthSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 fourthSquareP 1800 ((fourthSquareP-1)/47) + fourthSquareP)-1) fourthSquareP = 1 := by decide +kernel
theorem fourthP151 : powModFuel 2 fourthSquareP 1800 (fourthSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 fourthSquareP 1800 ((fourthSquareP-1)/151) + fourthSquareP)-1) fourthSquareP = 1 := by decide +kernel
theorem fourthP523 : powModFuel 2 fourthSquareP 1800 (fourthSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 fourthSquareP 1800 ((fourthSquareP-1)/523) + fourthSquareP)-1) fourthSquareP = 1 := by decide +kernel
theorem fourthP557 : powModFuel 2 fourthSquareP 1800 (fourthSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 fourthSquareP 1800 ((fourthSquareP-1)/557) + fourthSquareP)-1) fourthSquareP = 1 := by decide +kernel
theorem fourthQ2 : powModFuel 7 fourthSquareQ 3600 (fourthSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 7 fourthSquareQ 3600 ((fourthSquareQ-1)/2) + fourthSquareQ)-1) fourthSquareQ = 1 := by decide +kernel
theorem fourthQ47 : powModFuel 2 fourthSquareQ 3600 (fourthSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 fourthSquareQ 3600 ((fourthSquareQ-1)/47) + fourthSquareQ)-1) fourthSquareQ = 1 := by decide +kernel
theorem fourthQ151 : powModFuel 2 fourthSquareQ 3600 (fourthSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 fourthSquareQ 3600 ((fourthSquareQ-1)/151) + fourthSquareQ)-1) fourthSquareQ = 1 := by decide +kernel
theorem fourthQ523 : powModFuel 2 fourthSquareQ 3600 (fourthSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 fourthSquareQ 3600 ((fourthSquareQ-1)/523) + fourthSquareQ)-1) fourthSquareQ = 1 := by decide +kernel
theorem fourthQ557 : powModFuel 2 fourthSquareQ 3600 (fourthSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 fourthSquareQ 3600 ((fourthSquareQ-1)/557) + fourthSquareQ)-1) fourthSquareQ = 1 := by decide +kernel
end Erdos287
