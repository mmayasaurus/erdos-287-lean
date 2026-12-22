module

public import SmoothSquare

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem smoothP2 : powModFuel 17 smoothSquareP 1800 (smoothSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 17 smoothSquareP 1800 ((smoothSquareP-1)/2) + smoothSquareP)-1) smoothSquareP = 1 := by decide +kernel
theorem smoothP3 : powModFuel 3 smoothSquareP 1800 (smoothSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 3 smoothSquareP 1800 ((smoothSquareP-1)/3) + smoothSquareP)-1) smoothSquareP = 1 := by decide +kernel
theorem smoothP5 : powModFuel 2 smoothSquareP 1800 (smoothSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 smoothSquareP 1800 ((smoothSquareP-1)/5) + smoothSquareP)-1) smoothSquareP = 1 := by decide +kernel
theorem smoothP11 : powModFuel 2 smoothSquareP 1800 (smoothSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 smoothSquareP 1800 ((smoothSquareP-1)/11) + smoothSquareP)-1) smoothSquareP = 1 := by decide +kernel
theorem smoothP19 : powModFuel 2 smoothSquareP 1800 (smoothSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 smoothSquareP 1800 ((smoothSquareP-1)/19) + smoothSquareP)-1) smoothSquareP = 1 := by decide +kernel
theorem smoothP61 : powModFuel 2 smoothSquareP 1800 (smoothSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 smoothSquareP 1800 ((smoothSquareP-1)/61) + smoothSquareP)-1) smoothSquareP = 1 := by decide +kernel
theorem smoothP71 : powModFuel 2 smoothSquareP 1800 (smoothSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 smoothSquareP 1800 ((smoothSquareP-1)/71) + smoothSquareP)-1) smoothSquareP = 1 := by decide +kernel
theorem smoothP1123 : powModFuel 2 smoothSquareP 1800 (smoothSquareP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 smoothSquareP 1800 ((smoothSquareP-1)/1123) + smoothSquareP)-1) smoothSquareP = 1 := by decide +kernel
theorem smoothQ2 : powModFuel 7 smoothSquareQ 3600 (smoothSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 7 smoothSquareQ 3600 ((smoothSquareQ-1)/2) + smoothSquareQ)-1) smoothSquareQ = 1 := by decide +kernel
theorem smoothQ3 : powModFuel 2 smoothSquareQ 3600 (smoothSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 smoothSquareQ 3600 ((smoothSquareQ-1)/3) + smoothSquareQ)-1) smoothSquareQ = 1 := by decide +kernel
theorem smoothQ5 : powModFuel 2 smoothSquareQ 3600 (smoothSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 smoothSquareQ 3600 ((smoothSquareQ-1)/5) + smoothSquareQ)-1) smoothSquareQ = 1 := by decide +kernel
theorem smoothQ11 : powModFuel 3 smoothSquareQ 3600 (smoothSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 3 smoothSquareQ 3600 ((smoothSquareQ-1)/11) + smoothSquareQ)-1) smoothSquareQ = 1 := by decide +kernel
theorem smoothQ19 : powModFuel 2 smoothSquareQ 3600 (smoothSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 smoothSquareQ 3600 ((smoothSquareQ-1)/19) + smoothSquareQ)-1) smoothSquareQ = 1 := by decide +kernel
theorem smoothQ61 : powModFuel 2 smoothSquareQ 3600 (smoothSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 smoothSquareQ 3600 ((smoothSquareQ-1)/61) + smoothSquareQ)-1) smoothSquareQ = 1 := by decide +kernel
theorem smoothQ71 : powModFuel 2 smoothSquareQ 3600 (smoothSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 smoothSquareQ 3600 ((smoothSquareQ-1)/71) + smoothSquareQ)-1) smoothSquareQ = 1 := by decide +kernel
theorem smoothQ1123 : powModFuel 2 smoothSquareQ 3600 (smoothSquareQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 smoothSquareQ 3600 ((smoothSquareQ-1)/1123) + smoothSquareQ)-1) smoothSquareQ = 1 := by decide +kernel
end Erdos287
