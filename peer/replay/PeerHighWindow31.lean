import PeerHighWindow30
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh31P : Nat := 16884671
def peerHigh31H : Nat := peerHigh31P^709
def peerHigh31N : Nat := 2*peerHigh31H
def peerHigh31Q : Nat := peerHigh31N+1
def peerHigh31U : Nat := 13590*(peerHigh31N/5000)
private theorem peerHigh31BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh31BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh31BasePrime11 : Nat.Prime 11 := by norm_num
private theorem peerHigh31BasePrime29 : Nat.Prime 29 := by norm_num
private theorem peerHigh31BasePrime67 : Nat.Prime 67 := by norm_num
private theorem peerHigh31BasePrime79 : Nat.Prime 79 := by norm_num
private theorem peerHigh31BasePrime16884671 : Nat.Prime 16884671 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(11,1),(29,1),(67,1),(79,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh31BasePrime2 | exact peerHigh31BasePrime5 | exact peerHigh31BasePrime11 | exact peerHigh31BasePrime29 | exact peerHigh31BasePrime67 | exact peerHigh31BasePrime79
  · decide +kernel
theorem peerHigh31PrimeP : peerHigh31P.Prime := peerHigh31BasePrime16884671
theorem peerHigh31PrimeQ : peerHigh31Q.Prime :=
  prime_power_pocklington_fast peerHigh31P 709 peerHigh31Q 2 peerHigh31PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh31Window : intervalExcluded (peerHigh31N+1) peerHigh31U :=
  prime_power_adjacent_window peerHigh31P 708 peerHigh31Q peerHigh31N peerHigh31U 5 2
    peerHigh31PrimeP peerHigh31PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh31Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh31U :=
  intervalExcluded_join _ peerHigh30U _ _ peerHigh30Interval peerHigh31Window (by decide +kernel)
theorem peerHigh31Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh31U :=
  intervalExcluded_join _ peerHigh30U _ _ (peerHigh30Joined h) peerHigh31Window (by decide +kernel)
#print axioms peerHigh31PrimeQ
#print axioms peerHigh31Window
#print axioms peerHigh31Interval
#print axioms peerHigh31Joined
end Erdos287
