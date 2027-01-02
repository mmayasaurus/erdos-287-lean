import PeerHighWindow31
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh32P : Nat := 4483677165917
def peerHigh32H : Nat := peerHigh32P^405
def peerHigh32N : Nat := 6*peerHigh32H
def peerHigh32Q : Nat := peerHigh32N+1
def peerHigh32U : Nat := 13590*(peerHigh32N/5000)
private theorem peerHigh32BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh32BasePrime13 : Nat.Prime 13 := by norm_num
private theorem peerHigh32BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh32BasePrime29 : Nat.Prime 29 := by norm_num
private theorem peerHigh32BasePrime37 : Nat.Prime 37 := by norm_num
private theorem peerHigh32BasePrime269 : Nat.Prime 269 := by norm_num
private theorem peerHigh32BasePrime2886371 : Nat.Prime 2886371 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(29,1),(37,1),(269,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh32BasePrime2 | exact peerHigh32BasePrime5 | exact peerHigh32BasePrime29 | exact peerHigh32BasePrime37 | exact peerHigh32BasePrime269
  · decide +kernel
private theorem peerHigh32BasePrime29873 : Nat.Prime 29873 := by norm_num
private theorem peerHigh32BasePrime4483677165917 : Nat.Prime 4483677165917 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(2886371,1),(29873,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh32BasePrime2 | exact peerHigh32BasePrime13 | exact peerHigh32BasePrime2886371 | exact peerHigh32BasePrime29873
  · decide +kernel
theorem peerHigh32PrimeP : peerHigh32P.Prime := peerHigh32BasePrime4483677165917
theorem peerHigh32PrimeQ : peerHigh32Q.Prime :=
  prime_power_pocklington_fast peerHigh32P 405 peerHigh32Q 2 peerHigh32PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh32Window : intervalExcluded (peerHigh32N+1) peerHigh32U :=
  prime_power_adjacent_window peerHigh32P 404 peerHigh32Q peerHigh32N peerHigh32U 16 2
    peerHigh32PrimeP peerHigh32PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh32Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh32U :=
  intervalExcluded_join _ peerHigh31U _ _ peerHigh31Interval peerHigh32Window (by decide +kernel)
theorem peerHigh32Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh32U :=
  intervalExcluded_join _ peerHigh31U _ _ (peerHigh31Joined h) peerHigh32Window (by decide +kernel)
#print axioms peerHigh32PrimeQ
#print axioms peerHigh32Window
#print axioms peerHigh32Interval
#print axioms peerHigh32Joined
end Erdos287
