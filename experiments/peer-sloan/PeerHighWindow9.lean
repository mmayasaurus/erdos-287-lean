import PeerHighWindow8
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh9P : Nat := 4064647762261
def peerHigh9H : Nat := peerHigh9P^406
def peerHigh9N : Nat := 2*peerHigh9H
def peerHigh9Q : Nat := peerHigh9N-1
def peerHigh9U : Nat := 13590*(peerHigh9Q/5000)
private theorem peerHigh9BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh9BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh9BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh9BasePrime20129 : Nat.Prime 20129 := by norm_num
private theorem peerHigh9BasePrime15581 : Nat.Prime 15581 := by norm_num
private theorem peerHigh9BasePrime1121833 : Nat.Prime 1121833 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,2),(15581,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh9BasePrime2 | exact peerHigh9BasePrime3 | exact peerHigh9BasePrime15581
  · decide +kernel
private theorem peerHigh9BasePrime4064647762261 : Nat.Prime 4064647762261 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(5,1),(20129,1),(1121833,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh9BasePrime2 | exact peerHigh9BasePrime3 | exact peerHigh9BasePrime5 | exact peerHigh9BasePrime20129 | exact peerHigh9BasePrime1121833
  · decide +kernel
theorem peerHigh9PrimeP : peerHigh9P.Prime := peerHigh9BasePrime4064647762261
theorem peerHigh9PrimeQ : peerHigh9Q.Prime :=
  companion_pair_pocklington peerHigh9P 406 peerHigh9Q peerHigh9N 5 17008 peerHigh9PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh9Window : intervalExcluded (peerHigh9Q+1) peerHigh9U :=
  prime_power_adjacent_window_both peerHigh9Q 0 peerHigh9P 405 peerHigh9Q peerHigh9U 2 5
    peerHigh9PrimeQ peerHigh9PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh9Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh9U :=
  intervalExcluded_join _ peerHigh8U _ _ peerHigh8Interval peerHigh9Window (by decide +kernel)
theorem peerHigh9Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh9U :=
  intervalExcluded_join _ peerHigh8U _ _ (peerHigh8Joined h) peerHigh9Window (by decide +kernel)
#print axioms peerHigh9PrimeQ
#print axioms peerHigh9Window
#print axioms peerHigh9Interval
#print axioms peerHigh9Joined
end Erdos287
