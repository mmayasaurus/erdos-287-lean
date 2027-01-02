import PeerHighWindow49
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh50P : Nat := 4321477201805187539701
def peerHigh50H : Nat := peerHigh50P^237
def peerHigh50N : Nat := 16*peerHigh50H
def peerHigh50Q : Nat := peerHigh50N+1
def peerHigh50U : Nat := 13590*(peerHigh50N/5000)
private theorem peerHigh50BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh50BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh50BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh50BasePrime13 : Nat.Prime 13 := by norm_num
private theorem peerHigh50BasePrime29 : Nat.Prime 29 := by norm_num
private theorem peerHigh50BasePrime1237 : Nat.Prime 1237 := by norm_num
private theorem peerHigh50BasePrime1409 : Nat.Prime 1409 := by norm_num
private theorem peerHigh50BasePrime4561 : Nat.Prime 4561 := by norm_num
private theorem peerHigh50BasePrime227 : Nat.Prime 227 := by norm_num
private theorem peerHigh50BasePrime3529 : Nat.Prime 3529 := by norm_num
private theorem peerHigh50BasePrime4806499 : Nat.Prime 4806499 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(227,1),(3529,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh50BasePrime2 | exact peerHigh50BasePrime3 | exact peerHigh50BasePrime227 | exact peerHigh50BasePrime3529
  · decide +kernel
private theorem peerHigh50BasePrime4321477201805187539701 : Nat.Prime 4321477201805187539701 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,2),(13,1),(29,1),(1237,1),(1409,1),(4561,1),(4806499,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh50BasePrime2 | exact peerHigh50BasePrime3 | exact peerHigh50BasePrime5 | exact peerHigh50BasePrime13 | exact peerHigh50BasePrime29 | exact peerHigh50BasePrime1237 | exact peerHigh50BasePrime1409 | exact peerHigh50BasePrime4561 | exact peerHigh50BasePrime4806499
  · decide +kernel
theorem peerHigh50PrimeP : peerHigh50P.Prime := peerHigh50BasePrime4321477201805187539701
theorem peerHigh50PrimeQ : peerHigh50Q.Prime :=
  prime_power_pocklington_fast peerHigh50P 237 peerHigh50Q 2 peerHigh50PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh50Window : intervalExcluded (peerHigh50N+1) peerHigh50U :=
  prime_power_adjacent_window peerHigh50P 236 peerHigh50Q peerHigh50N peerHigh50U 43 2
    peerHigh50PrimeP peerHigh50PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh50Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh50U :=
  intervalExcluded_join _ peerHigh49U _ _ peerHigh49Interval peerHigh50Window (by decide +kernel)
theorem peerHigh50Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh50U :=
  intervalExcluded_join _ peerHigh49U _ _ (peerHigh49Joined h) peerHigh50Window (by decide +kernel)
#print axioms peerHigh50PrimeQ
#print axioms peerHigh50Window
#print axioms peerHigh50Interval
#print axioms peerHigh50Joined
end Erdos287
