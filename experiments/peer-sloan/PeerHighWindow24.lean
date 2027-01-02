import PeerHighWindow23
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh24P : Nat := 4501109
def peerHigh24H : Nat := peerHigh24P^770
def peerHigh24N : Nat := 2*peerHigh24H
def peerHigh24Q : Nat := peerHigh24N-1
def peerHigh24U : Nat := 13590*(peerHigh24Q/5000)
private theorem peerHigh24BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh24BasePrime181 : Nat.Prime 181 := by norm_num
private theorem peerHigh24BasePrime6217 : Nat.Prime 6217 := by norm_num
private theorem peerHigh24BasePrime4501109 : Nat.Prime 4501109 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(181,1),(6217,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh24BasePrime2 | exact peerHigh24BasePrime181 | exact peerHigh24BasePrime6217
  · decide +kernel
theorem peerHigh24PrimeP : peerHigh24P.Prime := peerHigh24BasePrime4501109
theorem peerHigh24PrimeQ : peerHigh24Q.Prime :=
  companion_pair_pocklington peerHigh24P 770 peerHigh24Q peerHigh24N 5 17021 peerHigh24PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh24Window : intervalExcluded (peerHigh24Q+1) peerHigh24U :=
  prime_power_adjacent_window_both peerHigh24Q 0 peerHigh24P 769 peerHigh24Q peerHigh24U 2 5
    peerHigh24PrimeQ peerHigh24PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh24Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh24U :=
  intervalExcluded_join _ peerHigh23U _ _ peerHigh23Interval peerHigh24Window (by decide +kernel)
theorem peerHigh24Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh24U :=
  intervalExcluded_join _ peerHigh23U _ _ (peerHigh23Joined h) peerHigh24Window (by decide +kernel)
#print axioms peerHigh24PrimeQ
#print axioms peerHigh24Window
#print axioms peerHigh24Interval
#print axioms peerHigh24Joined
end Erdos287
