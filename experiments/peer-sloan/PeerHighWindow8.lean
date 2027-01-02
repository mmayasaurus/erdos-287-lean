import PeerHighWindow7
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh8P : Nat := 101889859517
def peerHigh8H : Nat := peerHigh8P^465
def peerHigh8N : Nat := 4*peerHigh8H
def peerHigh8Q : Nat := peerHigh8N-1
def peerHigh8U : Nat := 13590*(peerHigh8Q/5000)
theorem peerHigh8PrimeP : peerHigh8P.Prime := by norm_num [peerHigh8P]
theorem peerHigh8PrimeQ : peerHigh8Q.Prime :=
  companion_pair_pocklington peerHigh8P 465 peerHigh8Q peerHigh8N 3 17008 peerHigh8PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh8Window : intervalExcluded (peerHigh8Q+1) peerHigh8U :=
  prime_power_adjacent_window_both peerHigh8Q 0 peerHigh8P 464 peerHigh8Q peerHigh8U 2 10
    peerHigh8PrimeQ peerHigh8PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh8Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh8U :=
  intervalExcluded_join _ peerHigh7U _ _ peerHigh7Interval peerHigh8Window (by decide +kernel)
theorem peerHigh8Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh8U :=
  intervalExcluded_join _ peerHigh7U _ _ (peerHigh7Joined h) peerHigh8Window (by decide +kernel)
#print axioms peerHigh8PrimeQ
#print axioms peerHigh8Window
#print axioms peerHigh8Interval
#print axioms peerHigh8Joined
end Erdos287
