import PeerHighWindow32
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh33P : Nat := 58122037
def peerHigh33H : Nat := peerHigh33P^660
def peerHigh33N : Nat := 2*peerHigh33H
def peerHigh33Q : Nat := peerHigh33N-1
def peerHigh33U : Nat := 13590*(peerHigh33Q/5000)
private theorem peerHigh33BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh33BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh33BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh33BasePrime523 : Nat.Prime 523 := by norm_num
private theorem peerHigh33BasePrime58122037 : Nat.Prime 58122037 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,4),(7,3),(523,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh33BasePrime2 | exact peerHigh33BasePrime3 | exact peerHigh33BasePrime7 | exact peerHigh33BasePrime523
  · decide +kernel
theorem peerHigh33PrimeP : peerHigh33P.Prime := peerHigh33BasePrime58122037
theorem peerHigh33PrimeQ : peerHigh33Q.Prime :=
  companion_pair_pocklington peerHigh33P 660 peerHigh33Q peerHigh33N 15 17026 peerHigh33PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh33Window : intervalExcluded (peerHigh33Q+1) peerHigh33U :=
  prime_power_adjacent_window_both peerHigh33Q 0 peerHigh33P 659 peerHigh33Q peerHigh33U 2 5
    peerHigh33PrimeQ peerHigh33PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh33Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh33U :=
  intervalExcluded_join _ peerHigh32U _ _ peerHigh32Interval peerHigh33Window (by decide +kernel)
theorem peerHigh33Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh33U :=
  intervalExcluded_join _ peerHigh32U _ _ (peerHigh32Joined h) peerHigh33Window (by decide +kernel)
#print axioms peerHigh33PrimeQ
#print axioms peerHigh33Window
#print axioms peerHigh33Interval
#print axioms peerHigh33Joined
end Erdos287
