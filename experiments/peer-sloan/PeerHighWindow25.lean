import PeerHighWindow24
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh25P : Nat := 8026979
def peerHigh25H : Nat := peerHigh25P^742
def peerHigh25N : Nat := 2*peerHigh25H
def peerHigh25Q : Nat := peerHigh25N-1
def peerHigh25U : Nat := 13590*(peerHigh25Q/5000)
private theorem peerHigh25BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh25BasePrime109 : Nat.Prime 109 := by norm_num
private theorem peerHigh25BasePrime36821 : Nat.Prime 36821 := by norm_num
private theorem peerHigh25BasePrime8026979 : Nat.Prime 8026979 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(109,1),(36821,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh25BasePrime2 | exact peerHigh25BasePrime109 | exact peerHigh25BasePrime36821
  · decide +kernel
theorem peerHigh25PrimeP : peerHigh25P.Prime := peerHigh25BasePrime8026979
theorem peerHigh25PrimeQ : peerHigh25Q.Prime :=
  companion_pair_pocklington peerHigh25P 742 peerHigh25Q peerHigh25N 5 17021 peerHigh25PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh25Window : intervalExcluded (peerHigh25Q+1) peerHigh25U :=
  prime_power_adjacent_window_both peerHigh25Q 0 peerHigh25P 741 peerHigh25Q peerHigh25U 2 5
    peerHigh25PrimeQ peerHigh25PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh25Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh25U :=
  intervalExcluded_join _ peerHigh24U _ _ peerHigh24Interval peerHigh25Window (by decide +kernel)
theorem peerHigh25Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh25U :=
  intervalExcluded_join _ peerHigh24U _ _ (peerHigh24Joined h) peerHigh25Window (by decide +kernel)
#print axioms peerHigh25PrimeQ
#print axioms peerHigh25Window
#print axioms peerHigh25Interval
#print axioms peerHigh25Joined
end Erdos287
